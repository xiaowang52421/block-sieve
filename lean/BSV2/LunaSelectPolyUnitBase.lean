import BSV2.UnitStepBuffers
import BSV2.PolyFixedDivision

/-! Word capacities and the realization of raw coefficient vectors. -/
namespace BSV2.Appendix.Product.Tape.Physical
open BSV2.RAM BSV2.RAM.FiniteWords

theorem peak_fits (u d a c : ℕ) (hc : a+1 ≤ c) :
    (u+2)^a+u+d+1 ≤ wordSize (u+d) c-1 := by
  let n := u+d
  have hp : (u+2)^a ≤ (n+2)^a := Nat.pow_le_pow_left (by dsimp [n]; omega) _
  have h1 : 1 ≤ (n+2)^a := Nat.one_le_pow _ _ (by omega)
  have h2 := Nat.mul_le_mul_right (n+1) h1
  have h3 : (n+2)^a+n+1 ≤ (n+2)^(a+1) := by
    rw [pow_succ]
    nlinarith only [h2]
  have h4 : (n+2)^(a+1) ≤ (n+2)^c := Nat.pow_le_pow_right (by omega) hc
  exact Nat.le_sub_one_of_lt (lt_of_le_of_lt
    (show (u+2)^a+u+d+1 ≤ (n+2)^c by dsimp [n] at *; omega)
    (word_fits n (by omega : 0 < c)))

theorem coeff_fits (n a b K : ℕ) (hK : a+b+1 ≤ K) : b ≤ wordSize n K := by
  have hb : b ≤ (n+2)^(a+b+1) :=
    (Nat.lt_two_pow_self.le).trans ((Nat.pow_le_pow_left (by omega : 2 ≤ n+2) b).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have hw : wordSize n (a+b+1) ≤ wordSize n K := by
    unfold wordSize wordBits
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hK)
  exact hb.trans ((word_fits n (by omega : 0 < a+b+1)).le.trans hw)

theorem raw_init {b n K u : ℕ} [NeZero b] (hu : u ≤ wordSize n K)
    (hb : b ≤ wordSize n K) (v : Fin u → ZMod b) (m : WordMemory n K) :
    ∃ w : WordMemory n K, BSV2.Appendix.Product.Machine.Raw (liftMem w) 0 v ∧
      ∀ i, u ≤ i → liftMem w i = liftMem m i := by
  let w : WordMemory n K := fun i =>
    if h : i.val < u then ⟨(v ⟨i.val,h⟩).val, (ZMod.val_lt _).trans_le hb⟩ else m i
  refine ⟨w,?_,?_⟩
  · intro i
    have hi : i.val < wordSize n K := i.isLt.trans_le hu
    simp [liftMem,hi,w,i.isLt]
  · intro i hi
    by_cases h : i < wordSize n K
    · simp [liftMem,h,w,show ¬i < u by omega]
    · simp [liftMem,h]

end BSV2.Appendix.Product.Tape.Physical
