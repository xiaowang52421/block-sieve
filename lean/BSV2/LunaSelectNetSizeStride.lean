import BSV2.ListedGridRow

/-! Polynomial control bounds for the length of a physical extension row. -/
namespace BSV2.RAM.Gen.ListedGrid
open BSV2.Appendix.Gen.Emit BSV2.ShortCost BSV2.Appendix.Product.Tape
open BSV2.Appendix.Product.Tape.Fixed
noncomputable section
variable {X : Type} {L : Level X} {u : X → ℕ}

private theorem bits_bound (h : Bound L u) : Bound L (fun x => bits (u x)) :=
  (h.add (.const 1)).mono (fun _ => Nat.add_le_add_right (Nat.log_le_self 2 _) 1)

private theorem width_bound (h : Bound L u) : Bound L (fun x => BSV2.Appendix.Product.Tape.width (u x)) := by
  unfold BSV2.Appendix.Product.Tape.width
  exact (Bound.const 2).mul
    (((((Bound.const 2).raised 32).mul (.const 1)).mul h).mul ((bits_bound h).raised 32))

private theorem depth_bound (h : Bound L u) : Bound L (fun x => BSV2.Appendix.Product.Tape.depth (u x)) := by
  unfold BSV2.Appendix.Product.Tape.depth
  exact (bits_bound h).mul ((bits_bound h).add (.const 2))

private theorem room_bound (h : Bound L u) : Bound L (fun x => BSV2.Appendix.Product.Tape.Fixed.room (u x)) := by
  have hw := width_bound h
  have hd := depth_bound h
  have hp : Bound L (fun x => BSV2.Appendix.Product.Tape.Fixed.page (u x)) := by
    unfold BSV2.Appendix.Product.Tape.Fixed.page
    exact ((Bound.const 2).add (((((Bound.const 3).mul hd).mul hw).mul (.const 6)).mul
      (.const 2))).add ((hw.mul ((Bound.const 2).raised 32)).mul (.const 2))
  have hb : Bound L (fun x => BSV2.Appendix.Product.Tape.Fixed.bytes (u x)) := by
    unfold BSV2.Appendix.Product.Tape.Fixed.bytes
    exact (hd.add (.const 1)).mul hw
  exact hp.add hb

theorem stride_bound (h : Bound L u) : Bound L (fun x => stride (u x)) := by
  have hu : Bound L (fun x => 2*u x) := (Bound.const 2).mul h
  have hr := room_bound hu
  have ho : Bound L (fun x => BSV2.Appendix.Product.Tape.Fixed.operandLength (2*u x)) := hu.add hr
  have hd : Bound L (fun x => BSV2.Appendix.Product.Tape.Fixed.divisorLength (2*u x)) :=
    ((((Bound.const 3).mul hu).add hr).add hr)
  exact (Bound.const 1).add (ho.add hd)

end
end BSV2.RAM.Gen.ListedGrid

