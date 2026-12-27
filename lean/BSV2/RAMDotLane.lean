import BSV2.RAMDotRule

/-! Value on a given packed lane after applying a site matrix. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes Finset
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a n m R : X → ℕ} {v w : ∀ x, V b (L x)} {r : X → ZMod b}

open RowMem

omit [NeZero b] in
theorem Mixer.at_lane {L N K R G U : ℕ} (S : Finset (Fin N))
    (W : Fin N → Fin K → Fin R → ZMod b) (D : Rows b L (R*G) N U)
    (k : Fin K) (g : Fin G) (j : Fin N × Fin U) (l : Fin L) :
    mix S W D (digit k g) j l =
      if j.1 ∈ S then ∑ r, W j.1 k r * D (digit r g) j l else 0 := by
  unfold mix
  rw [(digit_split ..).1,(digit_split ..).2]
  split
  · exact Finset.sum_apply _ _ _
  rfl

end BSV2.RAM
