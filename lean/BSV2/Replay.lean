import BSV2.Machine
import BSV2.BoundaryBatch

/-!
Shared tables are allocated before replay. This file counts lookups and stores,
does not count one circuit gate per *scalar*. The coefficient words are supplied
by the compiled tape, and can differ between slots.
-/
namespace BSV2.Packed
open Boundary
variable {b h : ℕ} {I O : Type}

structure Bank (b h : ℕ) where
  plus : Array (Block b h)
  times : Array (Block b h)
  plusLen : plus.size = 2^pairBits b h
  timesLen : times.size = 2^pairBits b h

def allocate (b h : ℕ) [NeZero b] : Bank b h :=
  ⟨table h (· + ·),table h (· * ·), table_size _ _,table_size _ _⟩

def fetch (A : Array (Block b h)) (ha : A.size = 2^pairBits b h) (x y : Block b h) :=
  A[(Word.join x y).val]'(by rw [ha]; exact (Word.join x y).isLt)

def instruction (B : Bank b h) (m : Mem b h) (ins : Inst b h) : Block b h :=
  let u := fetch B.times B.timesLen ins.a (m ins.left)
  let v := fetch B.times B.timesLen ins.bcoef (m ins.right)
  fetch B.plus B.plusLen u v

/-- A replay counter for the table primitives, random data reads and writes. -/
structure Events where
  lookup : ℕ
  readData : ℕ
  writeData : ℕ
  readTape : ℕ
  deriving DecidableEq

def replay (B : Bank b h) : List (Inst b h) → ℕ → Mem b h → Mem b h × Events
  | [],_,m => (m,⟨0,0,0,0⟩)
  | g::gs,d,m =>
    let result := instruction B m g
    let next := replay B gs (d+1) (Function.update m d result)
    (next.1,⟨3+next.2.lookup,2+next.2.readData,1+next.2.writeData,4+next.2.readTape⟩)

theorem events (B : Bank b h) (l : List (Inst b h)) (d : ℕ) (m : Mem b h) :
    (replay B l d m).2 = ⟨3*l.length,2*l.length,l.length,4*l.length⟩ := by
  induction l generalizing d m with
  | nil => rfl
  | cons g gs ih =>
    simp only [replay,ih,List.length_cons]
    congr 1 <;> omega

section Evaluation
variable [NeZero b]

theorem replay_eq (l : List (Inst b h)) (d : ℕ) (m : Mem b h) :
    (replay (allocate b h) l d m).1 = execute l d m := by
  induction l generalizing d m with
  | nil => rfl
  | cons g gs ih =>
    rw [replay,execute]
    exact ih _ _

theorem certified_batch (P : Net (ZMod b) I O)
    {m : Mem b h} {ρ : I → ℕ} {x : I → Vec b h} {d : ℕ}
    (hs : safe ρ d) (hx : represents m ρ x) :
    let tape := compile (P.specialize (Net.broadcast (J:=Lane b h))) ρ d
    let result := replay (allocate b h) tape.1 d m
    clean d tape.1 ∧ safe tape.2 (d+P.size) ∧
      (∀ o j, readVec (result.1 (tape.2 o)) j = P.run (fun i => x i j) o) ∧
      result.2 = ⟨3*P.size, 2*P.size, P.size, 4*P.size⟩ := by
  obtain ⟨hl,hc,hh⟩ := batch_correct P hs hx
  dsimp only
  refine ⟨hc,?_,?_,?_⟩
  · have he := (compile_clean (P.specialize (Net.broadcast (J:=Lane b h))) hs).2
    rw [Net.size_specialize] at he
    exact he
  · rw [replay_eq]
    exact hh
  · rw [events,hl]

end Evaluation

def packedIndex {b : ℕ} (h : ℕ) (i : ℕ) := (i/lanes b h, (⟨i%lanes b h,
  Nat.mod_lt i (lanes_pos ..)⟩ : Lane b h))

def packBatch (x : ℕ → I → ZMod b) (r : ℕ) (i : I) (j : Lane b h) :=
  x (r*lanes b h + j.val) i

theorem packedIndex_bound {r i : ℕ} (hi : i < r) :
    (packedIndex (b:=b) h i).1 < chunks r (lanes b h) := by
  apply (Nat.div_lt_iff_lt_mul (lanes_pos b h)).mpr
  exact hi.trans_le (chunk_cover r (lanes_pos ..))

theorem unpackBatch (P : Net (ZMod b) I O) (h : ℕ) (x : ℕ → I → ZMod b) (i : ℕ) (o : O) :
    let a := packedIndex (b:=b) h i
    (P.specialize Net.broadcast).run (packBatch x a.1) o a.2 = P.run (x i) o := by
  dsimp only
  rw [Net.run_broadcast]
  have he : i/lanes b h * lanes b h + i%lanes b h = i := by
    rw [Nat.mul_comm,Nat.div_add_mod]
  simp only [packBatch,packedIndex,he]

theorem batched_lookups (hb : 2 ≤ b) (h : ℕ) (P : Net (ZMod b) I O) (r : ℕ)
    (hr : lanes b h ≤ r) :
    h*(chunks r (lanes b h)*(3*P.size)) ≤ 96*slotBits b*r*P.size := by
  have h1 := lanes_lower hb h
  have h2 := chunk_upper r (lanes b h)
  calc
    _ ≤ (16*slotBits b*lanes b h)*(chunks r (lanes b h)*(3*P.size)) :=
      Nat.mul_le_mul_right _ h1
    _ = 48*slotBits b*(chunks r (lanes b h)*lanes b h)*P.size := by ring
    _ ≤ 48*slotBits b*(2*r)*P.size :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

end BSV2.Packed

