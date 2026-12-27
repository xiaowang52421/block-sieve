import BSV2.AppendixBankRun
import BSV2.RAMCubeRun

/-! The classical and fast programs accept the same physical cube,
despite using opposite orders for *naming* their Boolean variables.
Conjugation by the complement of all bits gives the exact transpose
and corresponds to reading the flat interval in reverse order. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM RAM.Tape RAM.Planes Tensor
variable {b k L B a d t n S i j N : ℕ} {m s w : Mem}
  {x : BoolGrid k → V b L}
variable {R : Type} [CommRing R]
open Finset

def mirror (k : ℕ) : BoolGrid k ≃ BoolGrid k :=
  Equiv.arrowCongr (Equiv.refl _) Fin.revPerm

def swapOrder (k : ℕ) : BoolGrid k ≃ BoolGrid k :=
  Equiv.arrowCongr Fin.revPerm (Equiv.refl _)

theorem mirror_invol (y : BoolGrid k) : mirror k (mirror k y) = y :=
  funext fun _ => Fin.rev_rev _

theorem swap_invol (y : BoolGrid k) : swapOrder k (swapOrder k y) = y :=
  funext fun i => congrArg y (Fin.rev_rev i)

theorem mirror_order (y z : BoolGrid k) :
    (∀ i, mirror k y i ≤ mirror k z i) ↔ ∀ i, z i ≤ y i := by
  apply forall_congr'
  intro i
  change (y i).rev ≤ (z i).rev ↔ _
  simp only [Fin.le_def,Fin.val_rev]
  have := (y i).isLt
  have := (z i).isLt
  omega

theorem swap_order (y z : BoolGrid k) :
    (∀ i, swapOrder k y i ≤ swapOrder k z i) ↔ ∀ i, y i ≤ z i := by
  change (∀ i : Fin k, y i.rev ≤ z i.rev) ↔ _
  exact ⟨fun h i => by simpa only [Fin.rev_rev] using h i.rev,fun h i => h i.rev⟩

def lowerShear (x : BoolGrid k → R) (y : BoolGrid k) :=
  ∑ z, if ∀ i, z i ≤ y i then x z else 0

theorem swap_shear (x : BoolGrid k → R) (y : BoolGrid k) :
    shearPower k (x ∘ swapOrder k) (swapOrder k y) = shearPower k x y := by
  rw [shearPower,← Equiv.sum_comp (swapOrder k)]
  simp only [swap_order,Function.comp_apply,swap_invol]
  rfl

theorem mirror_shear (x : BoolGrid k → R) (y : BoolGrid k) :
    shearPower k (x ∘ mirror k) (mirror k y) = lowerShear x y := by
  rw [shearPower,← Equiv.sum_comp (mirror k)]
  simp only [mirror_order,Function.comp_apply,mirror_invol]
  rfl

theorem mirror_pair (x y : BoolGrid k → R) :
    BSV2.pairing (shearPower k x) y = BSV2.pairing x (lowerShear y) := by
  simp only [BSV2.pairing,shearPower,lowerShear,Finset.sum_mul,Finset.mul_sum,ite_mul,
    mul_ite,zero_mul,mul_zero]
  rw [sum_comm]

theorem mirror_code_sum (y : BoolGrid k) :
    (cubeCode k (mirror k y)).val + (cubeCode k y).val + 1 = 2^k := by
  induction k with
  | zero => simp [cubeCode,wordCode,noLetters]
  | succ k ih =>
    change (cubeCode k (mirror k (Fin.tail y))).val + 2^k * (y 0).rev.val +
      ((cubeCode k (Fin.tail y)).val + 2^k * (y 0).val) + 1 = _
    have hc : (y 0).rev.val+(y 0).val=1 := by
      rw [Fin.val_rev]
      have := (y 0).isLt
      omega
    have h := congrArg (fun n => 2^k*n) hc
    rw [Nat.mul_add,Nat.mul_one] at h
    rw [pow_succ]
    have he := ih (Fin.tail y)
    omega

theorem mirror_code (y : BoolGrid k) :
    (cubeCode k (mirror k y)).val = 2^k-1-(cubeCode k y).val := by
  have := mirror_code_sum y
  omega

theorem coords_code (y : BoolGrid k) :
    Cube.coords (cubeCode k y) = swapOrder k y := by
  funext i
  have h : nth 2 (cubeCode k y).val i.val = (y i.rev).val := by
    rw [cubeCode,word_rev]
    exact nth_code (Equiv.refl _) (Equiv.refl _) _ i
  simp only [nth] at h
  change (if Packed.Bits.bit _ i.val then 1 else 0) = y i.rev
  rw [Packed.Bits.bit,Nat.testBit_eq_decide_div_mod_eq,h]
  generalize y i.rev=r
  fin_cases r <;> decide

end BSV2.Appendix.Gen.Emit.Bank
