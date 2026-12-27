import BSV2.SpectralMain
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.Lifts

/-! Lift primitive roots through p-power nilpotent ideals, retaining all unit differences. -/
namespace BSV2.Lifting
open Polynomial
variable {p d n J N : ℕ}

/-- Reduction of an integer modulo a prime factor. -/
def reduce (p d : ℕ) : ZMod (p^(d+1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self _ (Nat.succ_ne_zero d)) _

theorem reduce_surjective (p d : ℕ) : Function.Surjective (reduce p d) :=
  ZMod.castHom_surjective _

theorem reduce_kernel [Fact p.Prime] (x : ZMod (p^(d+1)))
    (h : reduce p d x = 0) : (p : ZMod (p^(d+1))) ∣ x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast] at h
  rw [← ZMod.natCast_zmod_val x]
  exact Nat.cast_dvd_cast ((ZMod.natCast_eq_zero_iff _ _).mp h)

theorem lift_monic {G : (ZMod p)[X]} (hG : G.Monic) (d : ℕ) :
    ∃ F : (ZMod (p^(d+1)))[X], F.map (reduce p d) = G ∧
      F.natDegree = G.natDegree ∧ F.Monic :=
  lifts_and_natDegree_eq_and_monic
    ((mem_lifts _).mpr (Polynomial.map_surjective _ (reduce_surjective p d) G)) hG

section Kernel
variable [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {F : (ZMod (p^(d+1)))[X]} {α : K}

def embed (K : Type) [Field K] [Algebra (ZMod p) K] (d : ℕ) :
    ZMod (p^(d+1)) →+* K :=
  (algebraMap (ZMod p) K).comp (reduce p d)

theorem lifted_eval (h : F.map (reduce p d) = minpoly (ZMod p) α) :
    F.eval₂ (embed (p:=p) K d) α = 0 := by
  unfold embed
  rw [← Polynomial.eval₂_map,h,← aeval_def,minpoly.aeval]

/-- No assumption that the extension ring is a field. Reduction has kernel pE. -/
theorem kernel (hi : IsIntegral (ZMod p) α) (hm : F.Monic)
    (h : F.map (reduce p d) = minpoly (ZMod p) α)
    (x : AdjoinRoot F) (hx : AdjoinRoot.lift _ _ (lifted_eval h) x = 0) :
    (p : AdjoinRoot F) ∣ x := by
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective x
  have hf : F ≠ 1 := by
    intro h1
    have he := minpoly.natDegree_pos hi
    rw [← h,h1,Polynomial.map_one,natDegree_one] at he
    exact Nat.lt_irrefl _ he
  have he : AdjoinRoot.mk F (g %ₘ F) = AdjoinRoot.mk F g := by
    rw [modByMonic_eq_sub_mul_div,map_sub,map_mul,AdjoinRoot.mk_self,zero_mul,sub_zero]
  rw [← he,AdjoinRoot.lift_mk] at hx
  unfold embed at hx
  rw [← Polynomial.eval₂_map, ← Polynomial.aeval_def] at hx
  have hmapped : (g %ₘ F).map (reduce p d) = 0 := by
    by_contra hh
    have hd := minpoly.dvd (ZMod p) α hx
    have hs : ((g %ₘ F).map (reduce p d)).natDegree < (minpoly (ZMod p) α).natDegree := by
      rw [← h,hm.natDegree_map]
      exact natDegree_map_le.trans_lt (natDegree_modByMonic_lt g hm hf)
    exact (minpoly.monic hi).not_dvd_of_natDegree_lt hh hs hd
  have hd : C (p:ZMod (p^(d+1))) ∣ (g %ₘ F) := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply reduce_kernel
    rw [← coeff_map, hmapped, coeff_zero]
  rw [← he]
  have hdiv := map_dvd (AdjoinRoot.mk F) hd
  rwa [AdjoinRoot.mk_C,map_natCast] at hdiv

end Kernel

section Residue
variable {E K : Type} [CommRing E] [Field K] [Finite K]
  (π : E →+* K) (hπ : ∀ x, π x = 0 → (p:E) ∣ x)
  (hnil : (p:E)^(d+1) = 0)

include hπ hnil
omit [Finite K] in
theorem unit_principal {z : E} (hz : π z = 1) : z^(p^d) = 1 := by
  obtain ⟨q,hq⟩ := hπ (z-1) (by rw [map_sub,hz,map_one,sub_self])
  have h : z = 1+(p:E)*q := by rw [← hq]; ring
  obtain ⟨y,hy⟩ := BlockSieve.LocalRepair.principal_power q p d
  rw [h,hy,hnil,zero_mul,add_zero]

theorem survives (hp : 0 < p) {z : E} (hz : π z ≠ 0) : IsUnit z := by
  let _ := Fintype.ofFinite K
  have h : π (z^(Fintype.card K-1)) = 1 := by
    rw [map_pow]
    exact FiniteField.pow_card_sub_one_eq_one _ hz
  have hu := unit_principal π hπ hnil h
  rw [← pow_mul] at hu
  exact IsUnit.of_pow_eq_one hu (Nat.mul_pos (Nat.sub_pos_of_lt Fintype.one_lt_card)
    (Nat.pow_pos hp)).ne'

theorem lift_phase (hp : 0 < p) {α : E} (hα : IsPrimitiveRoot (π α) J)
    (hpc : p.Coprime J) (hu : IsUnit (N:E)) (hj : N ∣ J) (hN : 0 < N) (hJ : 0 < J) :
    Nonempty (Phase E N) := by
  let w := (α^(p^d))^(J/N)
  have hw : w ^ N = 1 := by
    unfold w
    rw [← pow_mul,Nat.div_mul_cancel hj, ← pow_mul, Nat.mul_comm, pow_mul]
    exact unit_principal π hπ hnil (by rw [map_pow]; exact hα.pow_eq_one)
  have hwp : IsPrimitiveRoot (π w) N := by
    unfold w
    rw [map_pow,map_pow]
    exact (hα.pow_of_coprime _ (hpc.pow_left d)).pow hJ (Nat.div_mul_cancel hj).symm
  obtain ⟨u,hu⟩ := hu
  refine ⟨⟨hN,w,↑(u⁻¹),hw,?_,by rw [← hu]; exact u.inv_val⟩⟩
  intro j hj hlt
  apply survives π hπ hnil hp
  rw [map_sub, map_pow,map_one]
  exact sub_ne_zero.mpr (hwp.pow_ne_one_of_pos_of_lt hj.ne' hlt)

end Residue
end BSV2.Lifting

