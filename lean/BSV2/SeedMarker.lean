import BSV2.SeedStep

/-! The marker is nonzero on at least one component. Every component
which survives it is suitable for selecting the next polynomial. -/
namespace BSV2.Seed
open Polynomial
variable {p J q : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K]
  {G : (ZMod p)[X]}

theorem primitive_in (hq : q ∣ Fintype.card K-1) :
    ∃ a : K, IsPrimitiveRoot a q := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Kˣ)
  have he := IsPrimitiveRoot.orderOf g
  rw [hg,Nat.card_units,Nat.card_eq_fintype_card] at he
  exact ⟨_,IsPrimitiveRoot.coe_units_iff.mpr
    (he.pow (Nat.sub_pos_of_lt Fintype.one_lt_card) (Nat.div_mul_cancel hq).symm)⟩

structure Live (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (J : ℕ) {Q : (ZMod p)[X]} (v : AdjoinRoot Q) : Prop extends Split K Q where
  nonempty : v≠0
  primitive : ∀ x : Fiber K Q, x.atRoot v≠0 → IsPrimitiveRoot x.val J

noncomputable def marker (J : ℕ) (Q : (ZMod p)[X]) := AdjoinRoot.root Q ^ J - 1

theorem Model.live (h : Model K J G) (hq : q.Prime) (hd : J*q ∣ Fintype.card K-1) :
    Live K (J*q) (marker J (expand (ZMod p) q G)) := by
  let Q := expand (ZMod p) q G
  have hs := h.grow hq hd
  refine ⟨hs,?_,fun x hx => radical hq (h.project x) ?_⟩
  · intro he
    have ho (y : Fiber K Q) : y.val^J=1 := by
      have hr := hs.zero.mp he y
      simpa only [marker,map_sub,map_pow,map_one,Fiber.root,sub_eq_zero] using hr
    obtain ⟨x⟩ := hs.point
    obtain ⟨a,ha⟩ := primitive_in (K:=K) ((dvd_mul_left q J).trans hd)
    have hy : aeval (a*x.val) Q=0 := by
      rw [show Q = G.comp (X^q) from expand_eq_comp_X_pow _,aeval_comp,map_pow,aeval_X,
        mul_pow,ha.pow_eq_one,one_mul]
      obtain ⟨r,hr⟩ := x
      rw [expand_eq_comp_X_pow,aeval_comp,map_pow,aeval_X] at hr
      exact hr
    have ha' : a^J=1 := by
      have hx : (a*x.val)^J=1 := ho ⟨_,hy⟩
      rwa [mul_pow,ho x,mul_one] at hx
    have hp := h.1
    obtain ⟨j,hj⟩ := (ha.pow_eq_one_iff_dvd _).mp ha'
    have hj₀ : 0<j := Nat.pos_of_mul_pos_left (hj ▸ hp : 0<q*j)
    have hj₁ : j<J := by nlinarith only [hj,Nat.mul_lt_mul_of_pos_right hq.one_lt hj₀]
    exact (h.project x).pow_ne_one_of_pos_of_lt hj₀.ne' hj₁
      (by rw [← pow_mul,← hj,ho x])
  · simpa only [marker,map_sub,map_pow,map_one,Fiber.root,sub_ne_zero] using hx

end BSV2.Seed
