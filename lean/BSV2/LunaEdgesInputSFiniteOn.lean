import BSV2.LunaEdgesInputSFiniteResult

/-! Finite memory and register contracts for all realizable quotient tables. -/
namespace BSV2.RAM.AtResolution
open FiniteWords Cost
variable {b c K : ℕ} {T : ℕ → ℕ → ℕ} {q : Cmd} {R : ℕ → ℕ → Prop}

def FiniteOn (R : ℕ → ℕ → Prop) (b K : ℕ) (T : ℕ → ℕ → ℕ) (q : Cmd) : Prop :=
  0 < K ∧
  (∀ n, Nat.log 2 (n+2) ≤ wordBits n K ∧ wordBits n K ≤ 2*K*Nat.log 2 (n+2)) ∧
  (∀ n (F G : ℕ → ZMod b), ∃ w : WordMemory n K, Inputs n F G (liftMem w)) ∧
  (∀ n S, R n S → ∀ (F G : ℕ → ZMod b) (w : WordMemory n K) (v : WordRegisters n K q),
    Inputs n F G (liftMem w) → ∃ tr, WordResult T q n S K F G w v tr) ∧
  (∀ n S S', R n S → R n S' → ∀ (F G F' G' : ℕ → ZMod b), OnTable n F F' → OnTable n G G' →
    ∀ (w w' : WordMemory n K) (v v' : WordRegisters n K q)
      (tr tr' : Trace (WordMemory n K)),
      WordResult T q n S K F G w v tr → WordResult T q n S' K F' G' w' v' tr' →
      ∀ x ∈ quotients n, liftMem tr.out (cell 2 (key n x)) =
        liftMem tr'.out (cell 2 (key n x)))

def FiniteSolves := FiniteOn Resolution

theorem finiteOn_of_solvesOn [NeZero b] (h : SolvesOn R b c T q)
    (hR : ∀ n S, R n S → S ≤ n.sqrt) : FiniteOn R b (c+b+8) T q := by
  have hK : 3 ≤ c+b+8 := by omega
  refine ⟨by omega,fun n => word_bits_bounds n (by omega),?_,?_,?_⟩
  · intro n F G
    exact finite_inputs_exist n _ hK (by omega) F G
  · intro n S hs F G w v hw
    exact solvesOn_word_run h (by omega) hK hR hs F G w v hw
  · intro n S S' _ _ F G F' G' hf hg w w' v v' tr tr' ht ht'
    exact wordResult_agree hf hg ht ht'

theorem solves_finite [NeZero b] (h : Solves b c T q) :
    FiniteSolves b (c+b+8) T q :=
  finiteOn_of_solvesOn h (fun _ _ hs => hs.2.1)

end BSV2.RAM.AtResolution
