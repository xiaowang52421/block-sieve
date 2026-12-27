import BSV2.LunaSectionFixedReadBase

/-! Agreement of a linear circuit on its in-range tables and inputs. -/
namespace BSV2.Appendix.Product.Tape.Fixed
variable {R : Type} [CommRing R]

theorem applyLinear_tables_agree {P Q : Plan R} {a a' x : ℕ → R}
    (hw : P.width = Q.width) (hd : P.depth = Q.depth)
    (hf : ∀ i < P.depth, ∀ o < P.width, ∀ j < 6, P.front i o j = Q.front i o j)
    (hb : ∀ i < P.depth, ∀ o < P.width, ∀ j < 6, P.back i o j = Q.back i o j)
    (hp : ∀ o < P.width, ∀ j < 2^32, P.pairs o j = Q.pairs o j)
    (ha : ∀ i < P.width, a i = a' i) :
    ∀ o < P.width, applyLinear P a x o = applyLinear Q a' x o := by
  have front : ∀ o < P.width,
      run P.width P.front x P.depth o = run P.width Q.front x P.depth o :=
    run_tables_agree hf (fun _ _ => rfl)
  have pairs : ∀ o < P.width,
      dotPairs P.width P.pairs a (run P.width P.front x P.depth) o =
      dotPairs P.width Q.pairs a' (run P.width Q.front x P.depth) o :=
    fun o ho => dotPairs_tables_agree hp ha front ho
  have back := run_tables_agree hb pairs
  intro o ho
  change run P.width P.back
      (dotPairs P.width P.pairs a (run P.width P.front x P.depth)) P.depth o =
    run Q.width Q.back
      (dotPairs Q.width Q.pairs a' (run Q.width Q.front x Q.depth)) Q.depth o
  rw [← hw, ← hd]
  exact back o ho

end BSV2.Appendix.Product.Tape.Fixed