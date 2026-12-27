import BSV2.ShearEquivalence
import BSV2.UnitStepListingFit

/-! The effective shear hypothesis translates into an actual finite-word
generator with the same gate count and the same output numbering. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM
variable {b : ℕ} [NeZero b] {α : ℝ}

theorem GeneratedShear.unit (U : GeneratedShear b α) (ha : α ≤ 1) :
    ∃ K R, Machine.UnitStep.Fixed K R (Machine.compile U.body) ∧ ∀ k,
      (U.table k).Good (Tensor.shearPower k) ∧
      ((U.table k).count:ℝ) ≤ U.factor*(2:ℝ)^k*((k:ℝ)+1)^α ∧
      4*(U.table k).count+2^k < wordSize (2^k) K ∧
      ∃ m, Machine.UnitStep.Output (Machine.compile U.body) K R (2^k) [k]
        (160*(2^k*(k+2)^U.degree)) m ∧ Listing (U.table k) m := by
  obtain ⟨K,R,hK,hf,ht⟩ :=
    Machine.UnitStep.list_program U.body U.degree (4*U.factor+3) (le_refl 2)
  refine ⟨K,R,hf,fun k => ?_⟩
  obtain ⟨m,hm,hl⟩ := U.generate k
  have hc : ((U.table k).count:ℝ) ≤
      (U.factor:ℝ)*((2:ℕ):ℝ)^k*((k:ℝ)+1)^α := by simpa using U.count k
  exact ⟨U.good k,U.count k,Machine.UnitStep.listing_fit (le_refl 2) ha hK hc,
    m,ht k _ _ hm,hl⟩

end BSV2.Appendix.Gen.Emit.Bank
