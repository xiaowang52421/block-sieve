import BSV2.ShearListing

/-! Words beyond the public listing are unconstrained. A forward copy discards them and inserts the count at the final page address. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor RAM.Tape RAM.Planes
variable {b : ℕ} [NeZero b] {α : ℝ}

theorem Listing.stored {k S : ℕ} {P : ShearTable (ZMod b) k} {m w : Mem}
    (h : Listing P m) (hfit : 4*P.count+2^k ≤ S)
    (hc : w S=m 0)
    (hbody : ∀ i<S, w i=if i<4*m 0+2^k then m (i+1) else 0) :
    Stored (digitEquiv b).symm (cubeCode k) (cubeCode k) P w 0 S := by
  refine ⟨hfit,?_⟩
  intro i hi
  have hp : 0 < (2:ℕ)^k := by positivity
  rw [Nat.zero_add]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
  · rw [hbody i hl,h.count]
    split
    · exact h.prefix S i ‹_›
    · rw [datum,dite_eq_right (by omega),dite_eq_right (by omega),ite_eq_right (by omega)]
  · rw [hc,h.count,datum,dite_eq_right (by omega),dite_eq_right (by omega),ite_eq_left rfl]

end BSV2.Appendix.Gen.Emit.Bank
