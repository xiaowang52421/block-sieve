import BSV2.Parallel

/-! Unpack a bounded number of copies of a batched linear network. -/
namespace BSV2.Row

variable {R X : Type} [CommRing R] {r t L : ℕ}

/-- The final batch may be truncated. The case of an empty inner batch
    forces the requested batch to be empty as well. -/
theorem batch_unroll {f : (X → R) → X → R}
    (P : Net R (Fin t × X) (Fin t × X))
    (hp : P.run = batch t f) (hr : r ≤ L*t) :
    ∃ Q : Net R (Fin r × X) (Fin r × X),
      Q.run = batch r f ∧ Q.size ≤ L*P.size := by
  classical
  by_cases ht : t = 0
  · have hz : r = 0 := by simpa [ht] using hr
    subst r
    refine ⟨.finish (fun _ => none), ?_, ?_⟩
    · funext x p
      exact Fin.elim0 p.1
    · simp [Net.size]
  · have ht' : 0 < t := Nat.pos_of_ne_zero ht
    have h : Feasible (batch t f) P.size := ⟨P, hp, le_rfl⟩
    exact batch_pad ht' hr h

/-- The same unpacking also controls the transposed gate count. -/
theorem batch_unroll_transpose [Fintype X] {f : (X → R) → X → R}
    (P : Net R (Fin t × X) (Fin t × X))
    (hp : P.run = batch t f) (hr : r ≤ L*t) :
    ∃ Q : Net R (Fin r × X) (Fin r × X),
      Q.run = batch r f ∧ Q.size ≤ L*P.size ∧
      Q.transpose.size ≤ L*P.transpose.size := by
  classical
  obtain ⟨Q, hq, hs⟩ := batch_unroll P hp hr
  refine ⟨Q, hq, hs, ?_⟩
  have hc : Fintype.card (Fin r × X) ≤ L * Fintype.card (Fin t × X) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc
      r * Fintype.card X ≤ (L*t) * Fintype.card X := Nat.mul_le_mul_right _ hr
      _ = L * (t * Fintype.card X) := by ring
  rw [Net.transpose_size, Net.transpose_size]
  calc
    2*Q.size + Fintype.card (Fin r × X) ≤
        2*(L*P.size) + L*Fintype.card (Fin t × X) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hs) hc
    _ = L*(2*P.size + Fintype.card (Fin t × X)) := by ring

end BSV2.Row
