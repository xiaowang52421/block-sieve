import BSV2.RAMDirect
import BSV2.RAMInvariant

/-! A generic output pass. The expression sees the quotient, zero-based
index, square root and n in slots 0 through 3. An arbitrary read invariant
is required to survive updates of the output column. -/
namespace BSV2.RAM
open Expr Trace
variable {n b B u : ℕ} {m s : Mem} {e : Expr}

def emit (e : Expr) : Cmd :=
  .repeatN (slotsE 1 0) (.store (cellE 2 (nextE 0)) (save (entryE 2 1 (nextE 0)) e))

def front (s : Mem) (n : ℕ) := push (push s n) n.sqrt
def query (s : Mem) (n i : ℕ) := push (push (front s n) i) (entry n (i+1))

theorem emit_range (h : FitsTables b n B) (s : Mem) (P : Mem → Prop) (hp : P m)
    (hstable : ∀ v, P v → ∀ i ∈ initial (slots n), ∀ z, P (write v (cell 2 i) z))
    (F : ℕ → ZMod b)
    (step : ∀ i < slots n, ∀ v, P v →
      Runs v (query s n i) B u (F (entry n (i+1))).val e) :
    ∃ w, Cmd.Runs m (front s n) B (7+(2+slots n*(u+26))) w (emit e) ∧ P w ∧ Holds n 2 F w := by
  let I (k : ℕ) (v : Mem) := P v ∧ ∀ i ∈ initial k, v (cell 2 i) = (F (entry n i)).val
  have ctx : Context (front s n) n 1 0 := ⟨rfl,rfl⟩
  have ha := slots_ok h m ctx
  have hz : I 0 m := ⟨hp,fun i hi => by have := mem_initial.mp hi; omega⟩
  have hs (k : ℕ) (hk : k < slots n) (v : Mem) (hv : I k v) :
      ∃ w, Cmd.Runs v (push (front s n) k) B (u+23) w
        (.store (cellE 2 (nextE 0)) (save (entryE 2 1 (nextE 0)) e)) ∧ I (k+1) w := by
    have hx : k+1 ∈ initial (slots n) := mem_initial.mpr ⟨by omega,hk⟩
    have cx : Context (push (front s n) k) n 2 1 := ⟨rfl,rfl⟩
    have a := next_ok h v (s:=push (front s n) k) (k:=0) (x:=k) rfl hk
    have d := save_ok (entry_ok h cx a) (step k hk v hv.1)
    have g := Cmd.store_ok (cell_ok h (by decide : 2 < 3) a hx) d
    refine ⟨_,g.mono (by omega),hstable v hv.1 _ hx _,?_⟩
    intro i hi
    obtain ⟨hip,hle⟩ := mem_initial.mp hi
    rw [write]
    split
    next he =>
      have h' : i = k+1 := by unfold cell at he; omega
      rw [h']
    next he =>
      have h' : i ≠ k+1 := fun heq => he (congrArg (cell 2) heq)
      exact hv.2 i (mem_initial.mpr ⟨hip,by omega⟩)
  obtain ⟨w,hw,hp',hh⟩ := Cmd.repeat_const ha I hz hs
  refine ⟨w,hw,hp',?_⟩
  intro q hq
  rw [hh _ (key_mem hq),entry_key hq]

theorem emit_ok (h : FitsTables b n B) (s : Mem) (P : Mem → Prop) (hp : P m)
    (hstable : ∀ v, P v → ∀ i z, P (write v (cell 2 i) z))
    (F : ℕ → ZMod b)
    (step : ∀ i < slots n, ∀ v, P v →
      Runs v (query s n i) B u (F (entry n (i+1))).val e) :
    ∃ w, Cmd.Runs m (front s n) B (7+(2+slots n*(u+26))) w (emit e) ∧ P w ∧ Holds n 2 F w := by
  exact emit_range h s P hp (fun v hv i _ => hstable v hv i) F step

def wordFactor (b : ℕ) := (b+2)*2

theorem tables_fit (n b : ℕ) :
    FitsTables b n (2^wordBits n (wordFactor b)-1) := by
  have hc : 3 ≤ wordFactor b := by unfold wordFactor; omega
  have h := word_fits n (show 0 < wordFactor b by omega)
  have ha : (n+2)^wordFactor b ≤ 2^wordBits n (wordFactor b)-1 := by omega
  constructor
  · have hl : b+2 ≤ (n+2)^(b+2) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
    unfold ModFits
    refine le_trans ?_ ha
    rw [wordFactor,pow_mul]
    exact (show b*b+2*b ≤ (b+2)^2 by nlinarith).trans (Nat.pow_le_pow_left hl 2)
  · exact (Nat.pow_le_pow_right (by omega : 0 < n+2) hc).trans ha

end BSV2.RAM
