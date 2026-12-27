import BSV2.LunaSelectScalarUnroll

namespace BSV2.Row

variable {R X : Type} [CommRing R] [Fintype X] {b H r : ℕ}

/-- Expand the word-packed batch, charging one copy per lane. -/
theorem batch_chunks_unroll {f : (X → R) → X → R}
    (P : Net R (Fin (Boundary.chunks r (Boundary.lanes b H)) × X)
      (Fin (Boundary.chunks r (Boundary.lanes b H)) × X))
    (hp : P.run = batch (Boundary.chunks r (Boundary.lanes b H)) f) :
    ∃ Q : Net R (Fin r × X) (Fin r × X),
      Q.run = batch r f ∧ Q.size ≤ Boundary.lanes b H * P.size ∧
      Q.transpose.size ≤ Boundary.lanes b H * P.transpose.size := by
  apply batch_unroll_transpose P hp
  simpa only [Nat.mul_comm] using
    (Boundary.chunk_cover r (Boundary.lanes_pos b H))

end BSV2.Row
