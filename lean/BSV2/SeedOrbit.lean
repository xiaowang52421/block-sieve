import BSV2.SeedPeriod

/-! Compute the coefficients as a product of Frobenius conjugates. -/
namespace BSV2.Seed
open Polynomial Finset
variable {p d : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K]

noncomputable def orbit (p d : ℕ) {R : Type} [CommRing R] (x : R) :=
  ∏ i ∈ range d, (X - C (x^(p^i)))

omit [Fintype K] in
theorem p_inj (i : ℕ) : Function.Injective (fun x : K => x^(p^i)) := by
  induction i with
  | zero => intro x y h; simpa using h
  | succ i ih =>
    have hh := (FiniteField.frobeniusAlgHom (ZMod p) K).injective
    intro x y h
    apply ih
    apply hh
    change FiniteField.frobeniusAlgHom (ZMod p) K (x^(p^i)) =
      FiniteField.frobeniusAlgHom (ZMod p) K (y^(p^i))
    simpa only [FiniteField.frobeniusAlgHom_apply,ZMod.card,← pow_mul,← pow_succ] using h

omit [Fintype K] in
theorem conjugate (x : K) (i : ℕ) : aeval (x^(p^i)) (minpoly (ZMod p) x) = 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := aeval_algHom_apply (FiniteField.frobeniusAlgHom (ZMod p) K)
      (x^(p^i)) (minpoly (ZMod p) x)
    rw [ih,map_zero,FiniteField.frobeniusAlgHom_apply,ZMod.card,← pow_mul,← pow_succ] at h
    exact h

theorem distinct (x : K) (hd : (minpoly (ZMod p) x).natDegree=d) :
    Set.InjOn (fun i => x^(p^i)) (range d : Set ℕ) := by
  have hs (i j : ℕ) (h : i < j) (hj : j < d) (e : x^(p^i)=x^(p^j)) : False := by
    have hz : x^(p^(j-i)) = x := by
      apply p_inj (p:=p) i
      change (x^(p^(j-i)))^(p^i) = x^(p^i)
      rw [← pow_mul,← pow_add,Nat.sub_add_cancel h.le,e]
    have hw := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((degree_period x _).mpr hz)
    omega
  intro i hi j hj he
  obtain hi := mem_range.mp hi
  obtain hj := mem_range.mp hj
  exact le_antisymm (le_of_not_gt fun h => hs _ _ h hi he.symm)
    (le_of_not_gt fun h => hs _ _ h hj he)

theorem orbit_eq (x : K) (hd : (minpoly (ZMod p) x).natDegree=d) :
    orbit p d x = (minpoly (ZMod p) x).map (algebraMap _ K) := by
  classical
  let f (i : ℕ) := x^(p^i)
  let s := (range d).image f
  let P := (minpoly (ZMod p) x).map (algebraMap _ K)
  have hm := minpoly.monic (show IsIntegral (ZMod p) x from Algebra.IsIntegral.isIntegral _)
  have hp : P.Monic := hm.map _
  have hr : s.val ≤ P.roots := by
    rw [Multiset.le_iff_subset s.nodup]
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp (show y ∈ s from hy)
    rw [mem_roots hp.ne_zero,IsRoot.def,eval_map]
    exact conjugate x i
  have he : (∏ y ∈ s, (X-C y)) = orbit p d x :=
    Finset.prod_image (f:=fun y => X-C y) (distinct x hd)
  symm
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) hp ?_ ?_
  · change orbit p d x ∣ P
    rw [← he]
    exact (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (f:=fun a => X-C a) hr)).trans
      (prod_multiset_X_sub_C_dvd _)
  · unfold orbit
    rw [hm.natDegree_map,hd,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C,sum_const,card_range,smul_eq_mul,mul_one,le_refl]

end BSV2.Seed
