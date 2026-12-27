import BSV2.MachineRegisters
import BSV2.LunaSectionMachineUnique

/-! A finite program acting on two tables. No high-level interpreter occurs in the contract. Every input has a representation, and every completion of the remaining cells and registers is valid. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

open FiniteWords
variable {b K c n S R : ℕ} {q : Cmd} {xs : List ℕ}

def Handles (b K R : ℕ) (P : List Instr) (n : ℕ) (xs : List ℕ) (T : ℕ) :=
  ∀ F G : ℕ → ZMod b,
    (∃ w : Data (wordSize n K) R, Loaded xs w ∧ Inputs n F G (liftMem w.mem)) ∧
    (∀ w : Data (wordSize n K) R, Loaded xs w → Inputs n F G (liftMem w.mem) →
      ∃ v, Halts P T w v ∧ Holds n 2 (tableConvolution n F G) (liftMem v.mem))

def Solves (b K R : ℕ) (P : List Instr) (T : ℕ → ℕ) :=
  slots P ≤ R ∧
  (∀ n, Nat.log 2 (n+2) ≤ wordBits n K ∧ wordBits n K ≤ 2*K*Nat.log 2 (n+2)) ∧
  ∀ n, Handles b K R P n [n] (T n)

theorem Handles.result (h : Handles b K R P n xs t) (F G : ℕ → ZMod b)
    {w z : Data (wordSize n K) R} {a : ℕ}
    (hl : Loaded xs w) (hi : Inputs n F G (liftMem w.mem)) (ha : Halts P a w z) :
    Holds n 2 (tableConvolution n F G) (liftMem z.mem) := by
  obtain ⟨v,hv,ho⟩ := (h F G).2 w hl hi
  rw [halts_unique ha hv]
  exact ho

theorem Compiles.handles [NeZero b] (h : Compiles q P)
    (hK : 3 ≤ K) (hb : b ≤ K) (hr : slots P ≤ R) (hx : xs.length ≤ R)
    (hf : ∀ x ∈ xs, x ≤ n)
    (hh : ∀ (F G : ℕ → ZMod b) (m s : Mem), Inputs n F G m → ∃ out,
      Cmd.Runs m (frame s xs) (wordSize n K-1) t out q ∧
      Holds n 2 (tableConvolution n F G) out) :
    Handles b K R P n xs (40*t) := by
  have hm : 1 < wordSize n K := modulus_lt_word n K 1 (by omega)
  intro F G
  constructor
  · obtain ⟨m,hi⟩ := finite_inputs_exist n K hK hb F G
    obtain ⟨w,hw,hx'⟩ := load_exists (M:=wordSize n K) m (by omega) hx
      (fun x h => (hf x h).trans_lt (input_lt_word n K (by omega)))
    exact ⟨w,hx',hw.symm ▸ hi⟩
  · intro w hw hi
    obtain ⟨s,hs⟩ := hw.models
    obtain ⟨out,ho,hc⟩ := hh F G _ s hi
    obtain ⟨v,hv,he⟩ := h hm hr hs ho
    refine ⟨v,hv,fun x hx => ?_⟩
    let a : Fin (wordSize n K) := ⟨cell 2 (key n x), cell_lt_word n K hK (by decide) hx⟩
    change liftMem v.mem a.val = _
    rw [liftMem_at]
    exact (he a).symm.trans (hc x hx)

theorem Compiles.solves [NeZero b] {T : ℕ → ℕ} (h : Compiles q P)
    (hh : TablesWithin b c T q) :
    Solves b (c+b+8) (slots P+1) P (fun n => 40*T n) := by
  have hp := tablesWithin_word_mono hh (by omega : c ≤ c+b+8)
  refine ⟨Nat.le_succ _,fun n => word_bits_bounds n hp.1,fun n => ?_⟩
  apply h.handles (by omega) (by omega) (Nat.le_succ _) (by simp) (by simp)
  exact hp.2 n

end BSV2.RAM.Machine
