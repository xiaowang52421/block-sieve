import BSV2.AppendixLive

/-! The tick index of a section instruction can be read in every live frame. -/
namespace BSV2.Appendix.Gen.Emit.Frozen
variable {X : Type} {Γ : Frame X} {i : X → ℕ}

theorem sectionHalf (hi : Frozen Γ i) : Frozen Γ (fun x => i x/2) :=
  fun _ _ _ t => (hi t).quot (.const 2) (fun _ => by decide)

end BSV2.Appendix.Gen.Emit.Frozen

