import BSV2.SeedMarker
import Mathlib.FieldTheory.Finite.Extension

/-! Find the common orbit length by a bounded sequence of p-th
powers and zero tests. Neither the ambient field nor p^i has to be
represented by a word. -/
namespace BSV2.Seed
open Polynomial
variable {p J i d : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K]
  {Q : (ZMod p)[X]} {v : AdjoinRoot Q}

theorem degree_period (x : K) (i : ℕ) :
    (minpoly (ZMod p) x).natDegree ∣ i ↔ x^(p^i) = x := by
  have hi : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral _
  rw [(minpoly.irreducible hi).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,
    Nat.card_zmod,minpoly.dvd_iff,map_sub,map_pow,aeval_X,sub_eq_zero]

omit [Fintype K] [Algebra (ZMod p) K] in
theorem power_test {x : K} (hj : 0<J) (h : IsPrimitiveRoot x J) (i : ℕ) :
    x^(p^i) = x ↔ J ∣ p^i-1 := by
  have hx := h.ne_zero hj.ne'
  have hw : 1 ≤ p^i := Nat.pow_pos hp.out.pos
  conv_rhs => rw [← h.pow_eq_one_iff_dvd,← mul_left_inj' hx,one_mul,← pow_succ,Nat.sub_add_cancel hw]

noncomputable def test (p : ℕ) {R : Type} [CommRing R] (v z : R) (i : ℕ) :=
  v*(z^(p^i)-z)

structure Period (p : ℕ) {R : Type} [CommRing R] (v z : R) (d : ℕ) : Prop where
  positive : 0<d
  hit : test p v z d=0
  least : ∀ i : ℕ, 0 < i → test p v z i = 0 → d ≤ i

namespace Live
variable (h : Live K J v) (hj : 0<J)
include h hj

theorem test_iff (i : ℕ) : test p v (AdjoinRoot.root Q) i=0 ↔ J ∣ p^i-1 := by
  rw [h.toSplit.zero]
  simp only [test,map_mul,map_sub,map_pow,Fiber.root,mul_eq_zero,sub_eq_zero]
  constructor
  · intro hh
    obtain ⟨x,hx⟩ := h.toSplit.nonzero.mp h.nonempty
    exact (power_test hj (h.primitive x hx) _).mp ((hh x).resolve_left hx)
  · intro ht x
    by_cases hx : x.atRoot v=0
    · exact Or.inl hx
    exact Or.inr ((power_test hj (h.primitive x hx) _).mpr ht)

theorem period (x : Fiber K Q) (hx : x.atRoot v≠0) :
    Period p v (AdjoinRoot.root Q) (minpoly (ZMod p) x.val).natDegree := by
  have hx' (i) : test p v (AdjoinRoot.root Q) i=0 ↔
      (minpoly (ZMod p) x.val).natDegree ∣ i :=
    (h.test_iff hj i).trans (((power_test hj (h.primitive x hx) i).symm).trans
      (degree_period _ _).symm)
  exact ⟨minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _),
    (hx' _).mpr dvd_rfl,fun i hi hit => Nat.le_of_dvd hi ((hx' _).mp hit)⟩

theorem degree (hd : Period p v (AdjoinRoot.root Q) d) (x : Fiber K Q) (hx : x.atRoot v≠0) :
    (minpoly (ZMod p) x.val).natDegree=d := by
  have H := h.period hj x hx
  exact le_antisymm (H.least _ hd.positive hd.hit) (hd.least _ H.positive H.hit)

end Live
end BSV2.Seed
