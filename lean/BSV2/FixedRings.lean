import BSV2.Descent

/-! Local data needed from the appendix. For powers of 2 we realize the
extra ninth root by lifting a minimal polynomial in the field of 64 elements. -/
namespace BSV2.Kernel
open Appendix Lifting Polynomial Tensor
variable {p ν : ℕ} {α : ℝ}

def FourierBound (α : ℝ) : Prop :=
  ∀ {K : Type} [CommRing K] {l p ν : ℕ} [Fact p.Prime] [Fact l.Prime]
    (F : Phase K l) (_B : LocalData K p ν),
    (l=2 ∨ l=3) → p.Coprime l → Cheap l F.root α

noncomputable def primary (p ν : ℕ) [Fact p.Prime] : LocalData (Scalar p ν) p ν where
  residue := ZMod p
  field := inferInstance
  finite := inferInstance
  char := inferInstance
  reduce := Lifting.reduce p ν
  kernel := reduce_kernel
  nilpotent := by rw [← Nat.cast_pow]; exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl

theorem mod2_lift (ν : ℕ) :
    ∃ G : (Scalar 2 ν)[X], G.Monic ∧ 0 < G.natDegree ∧ G.natDegree ≤ 6 ∧
      Nonempty (LocalData (AdjoinRoot G) 2 ν) ∧ Sync.Local (AdjoinRoot G) ∧
      Nonempty (Phase (AdjoinRoot G) 3) ∧ Nonempty (Phase (AdjoinRoot G) 9) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨x,hx⟩ := field_root 2 (show 0 < 6 by decide) (show 9 ∣ 2^6-1 by decide)
  have hi : IsIntegral (ZMod 2) x := Algebra.IsIntegral.isIntegral _
  obtain ⟨G,hg,hd,hm⟩ := lift_monic (minpoly.monic hi) ν
  let π := AdjoinRoot.lift _ _ (lifted_eval hg)
  have hk := kernel hi hm hg
  have hn := nilpotent 2 ν G
  have hl : IsPrimitiveRoot (π (AdjoinRoot.root G)) 9 := by
    unfold π
    rw [AdjoinRoot.lift_root]
    exact hx
  have hphase (l : ℕ) (hp : 0 < l) (hdv : l ∣ 9) : Nonempty (Phase (AdjoinRoot G) l) :=
    lift_phase π hk hn (by decide) hl (by decide)
      (unit_of_order_coprime ((show Nat.Coprime 2 9 by decide).of_dvd_right hdv)) hdv hp (by decide)
  refine ⟨G,hm,hd.symm ▸ minpoly.natDegree_pos hi,?_,
    ⟨⟨GaloisField 2 6,inferInstance,inferInstance,inferInstance,π,hk,hn⟩⟩,?_,
    hphase 3 (by decide) (by decide),hphase 9 (by decide) dvd_rfl⟩
  · rw [hd]
    exact (minpoly.natDegree_le x).trans_eq (GaloisField.finrank 2 (by decide))
  · intro y
    by_cases he : π y = 0
    · exact Or.inr (survives π hk hn (by decide) (by
        rw [_root_.map_add,he,_root_.map_one,add_zero]; exact one_ne_zero))
    · exact Or.inl (survives π hk hn (by decide) he)

theorem at_two (hα : 0 ≤ α) (h : FourierBound α) (ν : ℕ) :
    Efficient α (U (Scalar 2 ν)) := by
  obtain ⟨G,hG,hpos,_,⟨B⟩,hl,⟨F⟩,⟨T⟩⟩ := mod2_lift ν
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have he := h F B (Or.inr rfl) (by decide)
  have hf := unpair hα (twinned hα (ternary hα hl T F he))
  exact descend (PowerVec.ofBasis (AdjoinRoot.powerBasis' hG)) hpos hf

theorem at_other (hp : p.Prime) (hp' : p ≠ 2) (hα : 0 ≤ α) (h : FourierBound α) (ν : ℕ) :
    Efficient α (U (Scalar p ν)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hu := Cost.radix_unit ν hp
  rw [Supply.base,ite_eq_right hp',Nat.cast_ofNat] at hu
  obtain ⟨u,hU⟩ := hu.exists_right_inv
  let F := twoPhase u (mul_comm _ _ |>.trans hU)
  have hcop := (Nat.coprime_primes hp (show Nat.Prime 2 by decide)).mpr hp'
  have he := h F (primary p ν) (Or.inl rfl) hcop
  exact unpair hα (twinned hα (binary hα F rfl he))

theorem all_primes (hp : p.Prime) (hα : 0 ≤ α) (h : FourierBound α) (ν : ℕ) :
    Efficient α (U (Scalar p ν)) := by
  by_cases he : p=2
  · subst p; exact at_two hα h ν
  · exact at_other hp he hα h ν

end BSV2.Kernel
