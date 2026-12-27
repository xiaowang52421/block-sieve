import BSV2.Multipoint
import BSV2.SparseCountGroup
import Mathlib.LinearAlgebra.Vandermonde

/-! Interpolation at any chosen k positions. Differences must be units, not merely nonzero. -/
namespace BSV2.Coding
open Finset Matrix SparseCount
variable {R E : Type} [CommRing R] [CommRing E] {s k N p ν : ℕ}

def Separated (z : Fin s → E) := ∀ i j, i ≠ j → IsUnit (z i - z j)

theorem units_prod {I : Type} {f : I → E} {S : Finset I}
    (h : ∀ i ∈ S, IsUnit (f i)) : IsUnit (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem separated_det {z : Fin k → E} (h : Separated z) :
    IsUnit (vandermonde z).det := by
  rw [Matrix.det_vandermonde]
  exact units_prod (fun i _ => units_prod (fun j hj => h _ _ (mem_Ioi.mp hj).ne'))

theorem select_separated {z : Fin s → E} (h : Separated z)
    {j : Fin k → Fin s} (hj : Function.Injective j) : Separated (z ∘ j) :=
  fun i t he => h _ _ (mt (@hj i t) he)

theorem interp {z : Fin s → E} (h : Separated z) {j : Fin k → Fin s}
    (hj : Function.Injective j) (x : Fin k → E) :
    ((vandermonde (z ∘ j))⁻¹).mulVec (fun a => eval z x (j a)) = x := by
  have hx : (fun a => eval z x (j a)) = (vandermonde (z ∘ j)).mulVec x := by
    funext a
    simp only [eval,Matrix.mulVec,dotProduct,vandermonde_apply,Function.comp_apply,mul_comm]
  rw [hx,mulVec_mulVec,Matrix.nonsing_inv_mul _ (separated_det (select_separated h hj)),one_mulVec]

theorem distinct_pow (F : Phase E N) (i j : ℕ) (hi : i < N) (h : j < i) :
    IsUnit (F.root^i - F.root^j) := by
  have ha := F.sep (i-j) (Nat.sub_pos_of_lt h) (lt_of_le_of_lt (Nat.sub_le ..) hi)
  have ho := IsUnit.of_pow_eq_one F.periodic F.pos.ne'
  have he : F.root^i - F.root^j = (F.root^(i-j)-1) * F.root^j := by
    rw [sub_mul,← pow_add,Nat.sub_add_cancel h.le, one_mul]
  rw [he]
  exact ha.mul (ho.pow _)

def points (F : Phase E N) (s : ℕ) (i : Fin s) : E :=
  if i.val=0 then 0 else F.root^(i.val-1)

theorem separated_points (F : Phase E N) (hs : s ≤ N+1) : Separated (points F s) := by
  intro i j hij
  have hn : i.val ≠ j.val := fun he => hij (Fin.ext he)
  have hu := IsUnit.of_pow_eq_one F.periodic F.pos.ne'
  unfold points
  split_ifs
  · omega
  · rw [zero_sub];exact (hu.pow _).neg
  · rw [sub_zero];exact hu.pow _
  · rcases lt_or_gt_of_ne hn with h|h
    · rw [← neg_sub]
      exact (distinct_pow F _ _ (by omega) (by omega)).neg
    · exact distinct_pow F _ _ (by omega) (by omega)

structure CodeField (p ν s : ℕ) where
  poly : Polynomial (ZMod (p^(ν+1)))
  monic : poly.Monic
  pos : 0 < poly.natDegree
  small : poly.natDegree ≤ extDegree p s
  z : Fin s → AdjoinRoot poly
  good : Separated z

theorem code_field (p ν s : ℕ) [hp : Fact p.Prime] : Nonempty (CodeField p ν s) := by
  let u := extDegree p s
  have hu : 0 < u := extDegree_pos _ _
  have hj : 1 < p^u := Nat.one_lt_pow hu.ne' hp.out.one_lt
  obtain ⟨F,hF,hpos,hsmall,h⟩ := Lifting.common_extension p ν hu (dvd_refl _)
  obtain ⟨phase⟩ := h (p^u-1) (by omega) dvd_rfl
  have hs : s ≤ p^u := extDegree_cover hp.out.two_le _
  exact ⟨⟨F,hF,hpos,hsmall,points phase s,separated_points phase (by omega)⟩⟩

namespace CodeField
variable (A : CodeField p ν s)
noncomputable def basis :
    PowerVec (ZMod (p^(ν+1))) (AdjoinRoot A.poly) A.poly.natDegree :=
  PowerVec.ofBasis (AdjoinRoot.powerBasis' A.monic)

theorem ntrivial (hp : p.Prime) : Nontrivial (AdjoinRoot A.poly) := by
  have : Fact (1 < p^(ν+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.one_lt⟩
  let i : Fin A.poly.natDegree := ⟨0,A.pos⟩
  have h := A.basis.unit i i
  rw [ite_eq_left rfl] at h
  refine ⟨⟨A.basis.T^i.val, 0, fun he => ?_⟩⟩
  rw [he,map_zero] at h
  exact zero_ne_one h

theorem unit_radix (hp : p.Prime) : IsUnit (Supply.base p:AdjoinRoot A.poly) := by
  have h := (Cost.radix_unit ν hp).map (AdjoinRoot.of A.poly)
  rwa [map_natCast] at h

end CodeField
end BSV2.Coding

