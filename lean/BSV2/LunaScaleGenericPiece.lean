import BSV2.LunaScaleGenericFamily

/-! Transport elementary monomial and shear layers to singleton padding. -/
namespace BSV2.Tensor.Padding
open Finset SparseCount
variable {g G : ℕ} {I : Fin g → Type} {E : Type} [CommRing E]
variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

def pullMono {X Y : Type} (f : Y ≃ X) (T : Mono X E) : Mono Y E :=
  ⟨f.trans (T.perm.trans f.symm), fun y => T.scale (f y)⟩

theorem pullMono_op {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : Y ≃ X) (T : Mono X E) (y x : Y) :
    (pullMono f T).op y x = T.op (f y) (f x) := by
  simp [Mono.op, pullMono, Equiv.symm_apply_eq]

def pullPair {X Y : Type} (f : Y ≃ X) (P : Pairing X) : Pairing Y :=
  ⟨P.size, P.dim, P.dim_le, f.trans P.split⟩

theorem pullPair_op {X Y : Type} (f : Y ≃ X) (P : Pairing X) (y x : Y) :
    pairOp (E:=E) (pullPair f P) y x = pairOp P (f y) (f x) := by
  rfl

theorem pullPair_sign {X Y : Type} (f : Y ≃ X) (P : Pairing X) (y : Y) :
    signAt (pullPair f P) y = signAt P (f y) := rfl

noncomputable def padPairs (P : Pairs I) (j : Fin G) : Pairing (Axis I j) :=
  if h : j.val < g then pullPair (axisEquiv j h) (P ⟨j.val,h⟩)
  else Pairing.trivial (Axis I j)

noncomputable def padPiece : Piece I E → Piece (Axis I : Fin G → Type) E
  | .mono T => .mono fun j =>
    if h : j.val < g then pullMono (axisEquiv j h) (T ⟨j.val,h⟩)
    else Mono.idle (Axis I j) E
  | .shear P => .shear (padPairs P)

theorem padPiece_factors (P : Piece I E) :
    factors (padPiece (G:=G) P) = padFamily (factors P) := by
  classical
  funext j
  ext y x
  cases P with
  | mono T =>
    by_cases h : j.val < g
    · simp only [padPiece, factors, Mono.axes, h, ↓reduceDIte, padFamily]
      exact pullMono_op (axisEquiv j h) (T ⟨j.val,h⟩) y x
    · simp only [padPiece, factors, Mono.axes, h, ↓reduceDIte, padFamily]
      rw [Mono.idle_op]
  | shear P =>
    by_cases h : j.val < g
    · simp only [padPiece, factors, pairFamily, padPairs, h, ↓reduceDIte, padFamily]
      exact pullPair_op (axisEquiv j h) (P ⟨j.val,h⟩) y x
    · simp only [padPiece, factors, pairFamily, padPairs, h, ↓reduceDIte, padFamily]
      rw [trivial_pair]

theorem chain_pad (ps : List (Piece I E)) :
    chain (ps.map (padPiece (G:=G))) = padFamily (chain ps) := by
  classical
  induction ps with
  | nil => exact (padFamily_one (I:=I) (G:=G) (E:=E)).symm
  | cons t ts ih =>
    simp only [List.map_cons, chain, ih, padPiece_factors]
    exact (padFamily_mul (chain ts) (factors t)).symm

theorem product_chain_pad (hg : g ≤ G) (ps : List (Piece I E))
    (y x : Address (Axis I : Fin G → Type)) :
    product (chain (ps.map (padPiece (G:=G)))) y x =
      product (chain ps) (lowerPoint hg y) (lowerPoint hg x) := by
  rw [chain_pad, product_pad hg]

theorem sum_head (hg : g ≤ G) (f : Fin G → ℤ)
    (hf : ∀ j, ¬ j.val < g → f j = 0) :
    (∑ j, f j) = ∑ i : Fin g, f (Fin.castLE hg i) := by
  let s := (univ : Finset (Fin g)).image (Fin.castLE hg)
  calc
    _ = ∑ j ∈ s, f j := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      apply hf
      intro h
      apply hj
      exact mem_image.mpr ⟨⟨j.val,h⟩,mem_univ _,Fin.ext rfl⟩
    _ = _ := by
      dsimp [s]
      rw [sum_image]
      intro x _ y _ h
      exact Fin.ext (congrArg (fun z : Fin G => z.val) h)

omit [∀ i, DecidableEq (I i)] in
theorem sign_pad (hg : g ≤ G) (P : Pairs I) (y : Address (Axis I : Fin G → Type)) :
    score (fun j => signAt (padPairs P j)) univ y =
      score (fun i => signAt (P i)) univ (lowerPoint hg y) := by
  classical
  simp only [score]
  rw [sum_head hg]
  · apply sum_congr rfl
    intro i _
    simp only [padPairs, show (Fin.castLE hg i).val < g from i.isLt,
      ↓reduceDIte, pullPair_sign, lowerPoint]
    rfl
  · intro j h
    simp only [padPairs, h, ↓reduceDIte]
    rfl

end BSV2.Tensor.Padding


