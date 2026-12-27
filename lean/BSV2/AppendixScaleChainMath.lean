import BSV2.AppendixScalePaired
import BSV2.Dense

/-! The mathematical operation evaluated by a streamline of compact
stages, including the reverse traversal of the transposed factors. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit
variable {b L U G : ℕ}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem eligible_of_whole (h : Whole J S) : eligible S J := fun _ => h.stable

noncomputable def layout (C : Radix.Letters I) (Q : Pairs I) (h : Whole J S) :=
  Grid.Layout.restrictTo C Q (eligible_of_whole h)
noncomputable def home (C : Radix.Letters I) (h : Whole J S) :=
  layout C (fun i => Pairing.trivial (I i)) h

def blockMatrix (W : PowerVec (ZMod b) E U) (J : Finset (Fin G)) (p : Piece I E) :=
  W.expandMatrix (partialOp (factors p) J)
def oriented (rev : Bool) (M : Matrix (Address I × Fin U) (Address I × Fin U) (ZMod b)) :=
  if rev then M.transpose else M
def evaluate (M : Matrix (Address I × Fin U) (Address I × Fin U) (ZMod b))
    (Y : Address I × Fin U → V b L) (x : Address I × Fin U) (j : Fin L) :=
  M.mulVec (fun z => Y z j) x

def effect (W : PowerVec (ZMod b) E U) (J : Finset (Fin G)) (rev : Bool) (p : Piece I E)
    (Y : Address I × Fin U → V b L) :=
  evaluate (oriented rev (blockMatrix W J p)) Y

theorem mono_effect (W : PowerVec (ZMod b) E U) (C : Radix.Letters I)
    (M : ∀ i, Mono (I i) E) (h : Whole J S) (rev : Bool)
    (Y : Address I × Fin U → V b L) :
    let D := home C h
    action W (narrow D (Mono.parallel (Mono.mask M J)) (axis_closed D M h)) rev (gather D Y) =
      gather D (effect W J rev (.mono M) Y) := by
  dsimp only
  rw [action_gather]
  funext x j
  change action W (Mono.parallel (Mono.mask M J)) rev Y (x.1.val,x.2) j = _
  rw [action_eq]
  simp only [gather,effect,evaluate,blockMatrix,factors,Mono.partial_eq,oriented,matrix]

theorem pair_effect (W : PowerVec (ZMod b) E U) (C : Radix.Letters I)
    (Q : Pairs I) (h : Whole J S) (rev : Bool)
    (Y : Address I × Fin U → V b L) :
    let D := layout C Q h
    paired D W rev (gather D Y)=gather D (effect W J rev (.shear Q) Y) := by
  dsimp only [layout]
  rw [paired_gather _ _ _ (eligible_of_whole h) h]
  funext x j
  have hx : x.1.val∈S := x.1.property
  simp only [gather,Grid.selectedAction,Coding.selected,Coding.strip_mem,hx,ite_true,
    effect,oriented,blockMatrix,factors,evaluate]

omit [∀ i, DecidableEq (I i)] in
theorem evaluate_mul (M N : Matrix (Address I × Fin U) (Address I × Fin U) (ZMod b))
    (Y : Address I × Fin U → V b L) : evaluate M (evaluate N Y)=evaluate (M*N) Y := by
  funext x j
  simp only [evaluate,Matrix.mulVec_mulVec]

def chainMatrix (W : PowerVec (ZMod b) E U) (J : Finset (Fin G)) (ps : List (Piece I E)) :=
  W.expandMatrix (partialOp (chain ps) J)

theorem chainMatrix_nil (W : PowerVec (ZMod b) E U) :
    chainMatrix W J ([] : List (Piece I E))=1 := by
  have he : partialOp (chain (I:=I) (E:=E) []) J=1 := by
    unfold partialOp
    rw [← product_one]
    congr 1
    funext i
    simp [onlyOn,chain]
  rw [chainMatrix,he,W.expand_one]

theorem chainMatrix_cons (W : PowerVec (ZMod b) E U) (p : Piece I E) (ps : List (Piece I E)) :
    chainMatrix W J (p::ps)=chainMatrix W J ps*blockMatrix W J p := by
  unfold chainMatrix blockMatrix
  rw [chain,restrict_mul,W.expand_mul]

def replayData (W : PowerVec (ZMod b) E U) (J : Finset (Fin G)) (rev : Bool)
    (ps : List (Piece I E)) (Y : Address I × Fin U → V b L) :=
  (if rev then ps.reverse else ps).foldl (fun Y p => effect W J rev p Y) Y

theorem replayData_matrix (W : PowerVec (ZMod b) E U) (rev : Bool)
    (ps : List (Piece I E)) (Y : Address I × Fin U → V b L) :
    replayData W J rev ps Y = evaluate (oriented rev (chainMatrix W J ps)) Y := by
  cases rev with
  | false =>
    induction ps generalizing Y with
    | nil =>
      rw [chainMatrix_nil]
      funext x j
      simp [replayData,oriented,evaluate]
    | cons p ps ih =>
      rw [chainMatrix_cons]
      change replayData W J false ps (effect W J false p Y) = _
      rw [ih]
      exact evaluate_mul _ _ _
  | true =>
    induction ps generalizing Y with
    | nil =>
      rw [chainMatrix_nil]
      funext x j
      simp [replayData,oriented,evaluate]
    | cons p ps ih =>
      unfold replayData
      simp only [ite_true,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [← show replayData W J true ps Y=ps.reverse.foldl (fun Y p => effect W J true p Y) Y from rfl,ih,
        chainMatrix_cons]
      change evaluate (blockMatrix W J p).transpose
        (evaluate (chainMatrix W J ps).transpose Y) = 
          evaluate (chainMatrix W J ps * blockMatrix W J p).transpose Y
      rw [Matrix.transpose_mul,evaluate_mul]

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain
