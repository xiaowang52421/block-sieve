import BSV2.RAMVanderBound

/-! Both actual orientations share the same upper bound, uniformly in the input block count. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine Coding.Chirp
variable {b L M u k s : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E] (B : PowerVec (ZMod b) E u) (t : E)

theorem both_fees {e : ℕ} (he : 1≤e) (hu : 1≤u) (ha : u≤4*e)
    (hb : ShortCost.bits (2*s) ≤ 4*e) (h : k≤s) (M : ℕ) :
    (forward B t h).fee M ≤ slope b * (s*M*e^35) ∧
    (backward B t h).fee M ≤ slope b * (s*M*e^35) := by
  have h₁ : u*(u*u) ≤ 4^3*e^3 := by
    rw [← mul_pow,show u*(u*u)=u^3 by ring]
    exact Nat.pow_le_pow_left ha _
  have h₂ := (Nat.le_mul_of_pos_left (u*u) hu).trans h₁
  exact ⟨estimate he h₁ h₂ (Nat.mul_le_mul_left _ ha) rfl hb,
    estimate he h₁ h₁ (h.trans (Nat.le_mul_of_pos_right _ (hu.trans ha))) rfl hb⟩

end BSV2.RAM.Hankel
