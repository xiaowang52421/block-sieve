import BSV2.LiftRoot

/-! A common free extension of controlled rank for *all* orders dividing J. -/
namespace BSV2.Lifting
open Polynomial Finset
variable {p d L J N S : ℕ}

theorem coprime_of_divides (hp : p.Prime) (hL : 0 < L) (hJ : J ∣ p^L - 1) :
    p.Coprime J := by
  refine hp.coprime_iff_not_dvd.mpr fun he => hp.not_dvd_one ?_
  have h := Nat.dvd_sub (dvd_pow_self p hL.ne') (he.trans hJ)
  have h' : 1 < p^L := Nat.one_lt_pow hL.ne' hp.one_lt
  rwa [show p^L - (p^L - 1) = 1 by omega] at h

theorem field_root (p : ℕ) [hp : Fact p.Prime] (hL : 0 < L) (hJ : J ∣ p^L - 1) :
    ∃ α : GaloisField p L, IsPrimitiveRoot α J := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(GaloisField p L)ˣ)
  have he := IsPrimitiveRoot.orderOf g
  rw [hg,Nat.card_units,GaloisField.card _ _ hL.ne'] at he
  have hh := Nat.sub_pos_of_lt (Nat.one_lt_pow hL.ne' hp.out.one_lt)
  have ha := he.pow hh (Nat.div_mul_cancel hJ).symm
  exact ⟨_,IsPrimitiveRoot.coe_units_iff.mpr ha⟩

theorem nilpotent (p d : ℕ) (G : (ZMod (p^(d+1)))[X]) :
    (p : AdjoinRoot G)^(d+1) = 0 := by
  have hn := (ZMod.natCast_eq_zero_iff (p^(d+1)) (p^(d+1))).mpr dvd_rfl
  have hh := congrArg (AdjoinRoot.of G) hn
  rwa [map_natCast,Nat.cast_pow,map_zero] at hh

theorem unit_of_order_coprime {G : (ZMod (p^(d+1)))[X]} (hh : p.Coprime N) :
    IsUnit (N : AdjoinRoot G) := by
  have h := ((ZMod.isUnit_iff_coprime N (p^(d+1))).mpr
    (hh.symm.pow_right _)).map (AdjoinRoot.of G)
  rwa [map_natCast] at h

/-- The algebraic part of the extension construction. The hypothesis is the
arithmetic divisibility, not the existence of a Fourier transform. -/
theorem local_common_extension (p d : ℕ) [hp : Fact p.Prime] (hL : 0 < L) (hJ : J ∣ p^L - 1) :
    ∃ G : (ZMod (p^(d+1)))[X], G.Monic ∧ 0 < G.natDegree ∧ G.natDegree ≤ L ∧
      (∀ x : AdjoinRoot G, IsUnit x ∨ IsUnit (1+x)) ∧
      ∀ N : ℕ, 0 < N → N ∣ J → Nonempty (Phase (AdjoinRoot G) N) := by
  obtain ⟨α,hα⟩ := field_root p hL hJ
  have hi : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral _
  obtain ⟨G,hg,hd,hm⟩ := lift_monic (minpoly.monic hi) d
  refine ⟨G,hm,hd.symm ▸ minpoly.natDegree_pos hi,?_,?_,?_⟩
  · rw [hd]
    exact (minpoly.natDegree_le α).trans_eq (GaloisField.finrank p hL.ne')
  · intro x
    have ht := @survives (p:=p) (d:=d) _ _ _ _ _ _
      (kernel hi hm hg) (nilpotent p d G) hp.out.pos
    by_cases he : AdjoinRoot.lift _ _ (lifted_eval hg) x = 0
    · exact Or.inr (ht (by rw [_root_.map_add, he,_root_.map_one,add_zero];exact one_ne_zero))
    · exact Or.inl (ht he)
  · intro N hN hj
    have ha : IsPrimitiveRoot (AdjoinRoot.lift _ _ (lifted_eval hg) (AdjoinRoot.root G)) J := by
      rw [AdjoinRoot.lift_root]; exact hα
    have hpc := coprime_of_divides hp.out hL hJ
    have hpj := Nat.pos_of_dvd_of_pos hJ (Nat.sub_pos_of_lt (Nat.one_lt_pow hL.ne' hp.out.one_lt))
    exact lift_phase _ (kernel hi hm hg) (nilpotent p d G) hp.out.pos ha hpc
      (unit_of_order_coprime (hpc.of_dvd_right hj)) hj hN hpj

theorem common_extension (p d : ℕ) [hp : Fact p.Prime] (hL : 0 < L) (hJ : J ∣ p^L - 1) :
    ∃ G : (ZMod (p^(d+1)))[X], G.Monic ∧ 0 < G.natDegree ∧ G.natDegree ≤ L ∧
      ∀ N : ℕ, 0 < N → N ∣ J → Nonempty (Phase (AdjoinRoot G) N) := by
  obtain ⟨G,hm,ha,hb,_,h⟩ := local_common_extension p d hL hJ
  exact ⟨G,hm,ha,hb,h⟩

section Coordinates
variable {R E : Type*} [CommRing R] [CommRing E] [Algebra R E]

noncomputable def coordinate (B : PowerBasis R E) (i : ℕ) : E →ₗ[R] R :=
  if h : i < B.dim then B.basis.coord ⟨i,h⟩ else 0

theorem coordinate_entry (B : PowerBasis R E) {a b : ℕ} (ha : a < B.dim) (hb : b < B.dim) :
    coordinate B a (B.gen^b) = if a=b then 1 else 0 := by
  unfold coordinate
  rw [dite_eq_left ha,Module.Basis.coord_apply,
    ← (show B.basis ⟨b,hb⟩ = B.gen^b from B.basis_eq_pow _),
    Module.Basis.repr_self,Finsupp.single_apply]
  simp only [Fin.ext_iff,eq_comm (a:=b)]

theorem coordinate_expand (B : PowerBasis R E) (x : E) :
    ∑ a ∈ range B.dim, B.gen ^ a * algebraMap R E (coordinate B a x) = x := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Eq.trans (sum_congr rfl ?_) (B.basis.sum_repr x)
  intro a _
  rw [B.basis_eq_pow,Algebra.smul_def,mul_comm]
  simp [coordinate,Module.Basis.coord_apply]

noncomputable def fromBasis {P : Layout S} (F : Phase E P.N)
    (B : PowerBasis R E) (h : B.dim = P.e) : FourierData R E P where
  F := F
  ξ := B.gen
  coord := coordinate B
  entry := fun _ ha _ hb => coordinate_entry B (ha.trans_eq h.symm) (hb.trans_eq h.symm)
  expand := fun z => by rw [← h]; exact coordinate_expand B z

end Coordinates

theorem data_of_order (p d : ℕ) [Fact p.Prime] (hL : 0 < L) (hJ : J ∣ p^L - 1) :
    ∃ G : (ZMod (p^(d+1)))[X], G.Monic ∧ 0 < G.natDegree ∧ G.natDegree ≤ L ∧
      ∀ {S : ℕ} (P : Layout S), P.e = G.natDegree → P.N ∣ J →
        Nonempty (FourierData (ZMod (p^(d+1))) (AdjoinRoot G) P) := by
  obtain ⟨G,hG,hp,hb,h⟩ := common_extension p d hL hJ
  refine ⟨G,hG,hp,hb,?_⟩
  intro S P he hN
  obtain ⟨F⟩ := h _ P.periodPos hN
  exact ⟨fromBasis F (AdjoinRoot.powerBasis' hG) he.symm⟩

end BSV2.Lifting

