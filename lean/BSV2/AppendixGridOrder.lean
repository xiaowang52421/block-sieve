import BSV2.AppendixGridEncoding

/-!
Packing a product of singletons and pairs drops precisely the inactive
coordinates. The packed order is proved bitwise, so any coordinate
order used in an abstract tensor statement gives the same shear.
-/
namespace BSV2.Appendix.Gen.Emit.Radix
open Finset
variable {G n r : ℕ} {a x y : Fin G → ℕ}

def below (k x y : ℕ) :=
  ∀ i < k, x.testBit i = true → y.testBit i = true

theorem below_cons {A B : ℕ} {u v : ℕ} (ha : u<2) (hb : v<2) :
    below (n+1) (u+2*A) (v+2*B) ↔ u ≤ v ∧ below n A B := by
  have h₀ : ((u+2*A).testBit 0 = true → (v+2*B).testBit 0 = true) ↔ u ≤ v := by
    rw [Nat.testBit_zero,Nat.testBit_zero,Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
    simp only [decide_eq_true_eq]
    omega
  have h₁ (i : ℕ) : (u+2*A).testBit (i+1) = A.testBit i := by
    rw [Nat.testBit_succ,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,Nat.zero_add]
  have h₂ (i : ℕ) : (v+2*B).testBit (i+1) = B.testBit i := by
    rw [Nat.testBit_succ,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hb,Nat.zero_add]
  constructor
  · intro h
    refine ⟨h₀.mp (h 0 (Nat.zero_lt_succ n)),fun i hi hi' => ?_⟩
    rw [← h₂]
    exact h _ (Nat.succ_lt_succ hi) ((h₁ i).trans hi')
  · rintro ⟨h,h'⟩ (_|i) hi
    · exact h₀.mpr h
    · rw [h₁,h₂]
      exact h' _ (Nat.lt_of_succ_lt_succ hi)

def binary (a : Fin G → ℕ) := fun i => 2^(a i)

theorem binary_order (ha : ∀ i, a i ≤ 1) (hx : ∀ i, x i < binary a i)
    (hy : ∀ i, y i < binary a i) :
    below (∑ i, a i) (number (binary a) x) (number (binary a) y) ↔
      ∀ i, x i ≤ y i := by
  induction G with
  | zero => simp [below]
  | succ G ih =>
    have ht := ih (a:=Fin.tail a) (x:=Fin.tail x) (y:=Fin.tail y)
      (fun i => ha i.succ) (fun i => hx i.succ) (fun i => hy i.succ)
    rw [Fin.sum_univ_succ,number,number,Fin.forall_fin_succ]
    have h₀ := ha 0
    have h₁ := hx 0
    have h₂ := hy 0
    rcases (show a 0=0 ∨ a 0=1 by omega) with e|e
    · simp only [binary,e,pow_zero] at h₁ h₂
      rw [show binary a 0=1 by simp [binary,e],e,Nat.zero_add,
        show x 0=0 by omega,show y 0=0 by omega,Nat.one_mul,Nat.one_mul,Nat.zero_add,
        Nat.zero_add,and_iff_right le_rfl]
      exact ht
    · rw [show binary a 0=2 by simp [binary,e]] at h₁ h₂ ⊢
      rw [e,Nat.add_comm 1,below_cons h₁ h₂]
      exact and_congr_right' ht

open SparseCount Tensor RAM

theorem below_coords {u v : Packed.Bits.Ix n} :
    below n u.val v.val ↔ ∀ i, Cube.coords u i ≤ Cube.coords v i := by
  have h (i : Fin n) : Cube.coords u i ≤ Cube.coords v i ↔
      (u.val.testBit i.val = true → v.val.testBit i.val = true) := by
    unfold Cube.coords Packed.Bits.bit
    cases u.val.testBit i.val <;> cases v.val.testBit i.val <;> decide
  simp only [h]
  exact ⟨fun p i => p i.val i.isLt,fun p i hi => p ⟨i,hi⟩⟩

end BSV2.Appendix.Gen.Emit.Radix
