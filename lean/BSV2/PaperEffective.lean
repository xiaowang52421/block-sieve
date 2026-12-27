import BSV2.ShearBigO
import BSV2.PaperShear

/-! The effective shear assumption in the asymptotic notation of the
transfer theorem. Only the generator and a conventional ordered listing
are specified. No memory layout of the convolution algorithm is required. -/
namespace BSV2.Paper
open RAM Appendix.Gen Appendix.Gen.Emit.Bank
attribute [local instance] part_ne
variable {b : ℕ} {α : ℝ}

def Effective (b : ℕ) (α : ℝ) : Prop :=
  ∀ i : Part b, ∃ (q : Cmd) (T : ∀ j, ShearTable (ZMod i.modulus) j),
    AsymptoticShear i.modulus α q T

theorem effective_iff : Effective b α ↔ Main.GeneratedKernels b α := by
  constructor
  · intro h i
    obtain ⟨_,_,ht⟩ := h i
    obtain ⟨U,_⟩ := ht.explicit
    exact ⟨U⟩
  · intro h i
    obtain ⟨U⟩ := h i
    exact ⟨_,_,U.asymptotic⟩

theorem effective_shear (b : ℕ) (hl : 1/2 < α) : Effective b α :=
  effective_iff.mpr (listings b hl)

theorem effective_transfer (hb : 2 ≤ b) (h : Effective b α)
    (hl : 1/2 ≤ α) (hu : α ≤ 1) :
    Exponent b (α-1/2) ∧ Exponent b ((α-1/2)/2) ∧
    ∃ (q : Cmd) (k : ℕ), Variable b α k q :=
  let a := effective_iff.mp h
  ⟨transfer hb a hl hu,balance hb a hl hu,resolution hb a hl hu⟩

end BSV2.Paper
