import BSV2.SeedSeparation

/-! If G describes one primitive J-th root, the roots of G(X^q)
are q-th radicals of its conjugates. Marking by X^J - 1 selects
exactly the primitive (J q)-th roots, even when q divides J. -/
namespace BSV2.Seed
open Polynomial
variable {p J q : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {G : (ZMod p)[X]}

def Model (K : Type) [Field K] [Algebra (ZMod p) K] (J : ℕ) (G : (ZMod p)[X]) :=
  0<J ∧ ∃ x : K, IsPrimitiveRoot x J ∧ G=minpoly (ZMod p) x

theorem radical {x : K} (hq : q.Prime) (h : IsPrimitiveRoot (x^q) J) (h' : x^J≠1) :
    IsPrimitiveRoot x (J*q) := by
  have he : x^(J*q)=1 := by rw [Nat.mul_comm,pow_mul,h.pow_eq_one]
  have hc := IsPrimitiveRoot.orderOf (x^J)
  have hd := (hc.pow_eq_one_iff_dvd q).mp (by rwa [← pow_mul])
  have hw := (Nat.dvd_prime hq).mp hd
  have ha : IsPrimitiveRoot (x^J) q := hw.resolve_left
    (fun e => h' (by simpa only [e,pow_one] using hc.pow_eq_one)) ▸ hc
  refine ⟨he,fun k hk => ?_⟩
  have hj := (h.pow_eq_one_iff_dvd k).mp (by rw [← pow_mul,Nat.mul_comm,pow_mul,hk,one_pow])
  obtain ⟨r,rfl⟩ := hj
  exact Nat.mul_dvd_mul_left _ ((ha.pow_eq_one_iff_dvd _).mp (by rwa [← pow_mul]))

namespace Model
variable [Fintype K] (h : Model K J G)
include h

theorem basic : G.Monic ∧ 0<G.natDegree ∧ G ∣ X^J-1 := by
  obtain ⟨_,x,hx,rfl⟩ := h
  have hi : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral _
  exact ⟨minpoly.monic hi,minpoly.natDegree_pos hi,minpoly.dvd _ x
    (by rw [map_sub,map_pow,aeval_X,hx.pow_eq_one,map_one,sub_self])⟩

theorem all (x : K) (hx : aeval x G=0) : IsPrimitiveRoot x J := by
  obtain ⟨_,a,ha,rfl⟩ := h
  have hi : IsIntegral (ZMod p) a := Algebra.IsIntegral.isIntegral _
  have he := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) hx (minpoly.monic hi)
  have aux (s : K) (k : ℕ) : s^k=1 ↔ minpoly (ZMod p) s ∣ X^k-1 := by
    rw [minpoly.dvd_iff, map_sub, map_pow, aeval_X, map_one,sub_eq_zero]
  refine ⟨(aux x _).mpr (he ▸ (aux a _).mp ha.pow_eq_one),fun k hk => ?_⟩
  exact ha.dvd_of_pow_eq_one k ((aux a k).mpr (he.symm ▸ (aux x k).mp hk))

theorem grow (hq : q.Prime) (hd : J*q ∣ Fintype.card K-1) :
    Split K (expand (ZMod p) q G) := by
  obtain ⟨hm,hg,hh⟩ := h.basic
  refine ⟨hm.expand hq.pos,by rw [natDegree_expand]; exact Nat.mul_pos hg hq.pos,?_⟩
  have he := _root_.map_dvd (expand (ZMod p) q) hh
  rw [map_sub,map_pow,expand_X,map_one,← pow_mul,Nat.mul_comm q J] at he
  let Q := expand (ZMod p) q G
  have hr := AdjoinRoot.mk_eq_zero.mpr he
  rw [map_sub,map_pow,map_one,AdjoinRoot.mk_X,sub_eq_zero] at hr
  obtain ⟨t,ht⟩ := hd
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub,map_pow,AdjoinRoot.mk_X,sub_eq_zero]
  rw [show Fintype.card K = J*q*t+1 by have := Fintype.one_lt_card (α:=K); omega,
    pow_succ,pow_mul,hr,one_pow,one_mul]

theorem project (x : Fiber K (expand (ZMod p) q G)) :
    IsPrimitiveRoot (x.val^q) J := by
  apply h.all
  obtain ⟨y,hx⟩ := x
  rw [expand_eq_comp_X_pow,aeval_comp,map_pow,aeval_X] at hx
  exact hx

end Model
end BSV2.Seed
