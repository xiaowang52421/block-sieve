import BSV2.PolyTapePlan

/-! Evaluation only inspects the in-range portion of each rectangular table. -/
namespace BSV2.Appendix.Product.Tape
open Finset
variable {R : Type} [CommRing R] {W n o : ℕ}
  {x y x' y' : ℕ → R}

theorem act_tables_agree {L M : Layer R}
    (hL : ∀ o < W, ∀ j < 6, L o j = M o j)
    (hx : ∀ i < W, x i = y i) (ho : o < W) :
    act W L x o = act W M y o := by
  unfold act
  apply sum_congr rfl
  intro j hj
  rw [hL o ho j (mem_range.mp hj)]
  unfold Tap.eval
  split
  next h => rw [hx _ h]
  next => rfl

theorem run_tables_agree {L M : ℕ → Layer R}
    (hL : ∀ i < n, ∀ o < W, ∀ j < 6, L i o j = M i o j)
    (hx : ∀ i < W, x i = y i) :
    ∀ o < W, run W L x n o = run W M y n o := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    intro o ho
    exact act_tables_agree (hL n (Nat.lt_succ_self _))
      (ih (fun i hi => hL i (Nat.lt_succ_of_lt hi))) ho

theorem source_tables_agree (hx : ∀ i < W, x i = y i) (a : ℕ) :
    source W x a = source W y a := by
  unfold source
  split
  next h => exact hx _ h
  next => rfl

theorem dotPairs_tables_agree {P Q : Pairs}
    (hP : ∀ o < W, ∀ j < 2^32, P o j = Q o j)
    (hx : ∀ i < W, x i = x' i) (hy : ∀ i < W, y i = y' i) (ho : o < W) :
    dotPairs W P x y o = dotPairs W Q x' y' o := by
  unfold dotPairs
  apply sum_congr rfl
  intro j hj
  rw [hP o ho j (mem_range.mp hj), source_tables_agree hx, source_tables_agree hy]

theorem Plan.eval_agree {P Q : Plan R}
    (hw : P.width = Q.width) (hd : P.depth = Q.depth)
    (hf : ∀ i < P.depth, ∀ o < P.width, ∀ j < 6, P.front i o j = Q.front i o j)
    (hb : ∀ i < P.depth, ∀ o < P.width, ∀ j < 6, P.back i o j = Q.back i o j)
    (hp : ∀ o < P.width, ∀ j < 2^32, P.pairs o j = Q.pairs o j) (x y : ℕ → R) :
    ∀ o < P.width, P.eval x y o = Q.eval x y o := by
  have front (z : ℕ → R) : ∀ o < P.width,
      run P.width P.front z P.depth o = run P.width Q.front z P.depth o :=
    run_tables_agree hf (fun _ _ => rfl)
  have pairs : ∀ o < P.width,
      dotPairs P.width P.pairs (run P.width P.front x P.depth)
        (run P.width P.front y P.depth) o =
      dotPairs P.width Q.pairs (run P.width Q.front x P.depth)
        (run P.width Q.front y P.depth) o :=
    fun o ho => dotPairs_tables_agree hp (front x) (front y) ho
  have back := run_tables_agree hb pairs
  intro o ho
  change run P.width P.back
      (dotPairs P.width P.pairs (run P.width P.front x P.depth) (run P.width P.front y P.depth))
      P.depth o =
    run Q.width Q.back
      (dotPairs Q.width Q.pairs (run Q.width Q.front x Q.depth) (run Q.width Q.front y Q.depth))
      Q.depth o
  rw [← hw, ← hd]
  exact back o ho
end BSV2.Appendix.Product.Tape