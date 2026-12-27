import BSV2.LunaRateFixedLinear

/-! Restrict the fixed-input network to a short input and output. -/
namespace BSV2.Appendix.Product.Tape.Fixed
variable {R : Type} [CommRing R]

theorem linear_short_cost (P : Plan R) (a : ℕ → R) {u : ℕ} (h : 2*u ≤ P.width) :
    Feasible (fun (x : Fin u → R) (o : Fin (2*u)) =>
      applyLinear P a (coefficient u x) o.val) P.cost := by
  let s : Fin P.width → Option (Fin u) := fun i =>
    if hi : i.val < u then some ⟨i.val,hi⟩ else none
  let t (o : Fin (2*u)) : Fin P.width := ⟨o.val,o.isLt.trans_le h⟩
  have he (x : Fin u → R) : clip (wires s x) = coefficient u x := by
    funext i
    by_cases hi : i < u
    · have hi' : i < P.width := hi.trans_le (by omega)
      simp only [clip,hi',dite_true,wires,s,hi,read,Option.elim_some,coefficient]
    · by_cases hi' : i < P.width
      · simp only [clip,hi',dite_true,wires,s,hi,dite_false,read,Option.elim_none,coefficient]
      · simp only [clip,hi',dite_false,coefficient,hi]
  have hf := ((linear_cost P a).pre s).post t
  apply hf.congr
  intro x o
  change applyLinear P a (clip (wires s x)) o.val =
    applyLinear P a (coefficient u x) o.val
  rw [he]

end BSV2.Appendix.Product.Tape.Fixed
