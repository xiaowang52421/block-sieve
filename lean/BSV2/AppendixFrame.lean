import BSV2.AppendixCharts

/-!
A column consists of two copies of M specified digits and one auxiliary
space. Extraction puts the unchanged digits first and the active pair last.
-/
namespace BSV2.Appendix
open Finset Matrix
variable {l M : ℕ} {I K : Type} [CommRing K]

abbrev Side (l M : ℕ) (I : Type) := Plane l M × Vec l I
abbrev Frame (l M : ℕ) (I : Type) := Twins (Side l M I)
abbrev Axis (l : ℕ) (I : Type) := ZMod l × Vec l I
abbrev Other {M : ℕ} (j : Fin M) := {i : Fin M // i ≠ j}
abbrev Rest (l : ℕ) {M : ℕ} (j : Fin M) := Vec l (Other j)
abbrev All (M : ℕ) (I : Type) := Fin M ⊕ I
abbrev Coordinates (M : ℕ) (I : Type) := All M I ⊕ All M I

def frameDim (M D : ℕ) := 2*(M+D)

def halves (l M : ℕ) (I : Type) : Frame l M I ≃ Duo l (All M I) :=
  (glue l (Fin M) I).prodCongr (glue l (Fin M) I)

def chart (l M : ℕ) (I : Type) : Frame l M I ≃ Vec l (Coordinates M I) :=
  (halves l M I).trans (glue l (All M I) (All M I))

def extract (l : ℕ) (I : Type) (j : Fin M) : Side l M I ≃ Rest l j × Axis l I :=
  (((Equiv.piSplitAt j (fun _ => ZMod l)).trans (Equiv.prodComm ..)).prodCongr (Equiv.refl _)).trans
    (Equiv.prodAssoc ..)

def extractPair (l : ℕ) (I : Type) (j : Fin M) :
    Frame l M I ≃ Twins (Rest l j) × Twins (Axis l I) :=
  ((extract l I j).prodCongr (extract l I j)).trans (Equiv.prodProdProdComm ..)

def extractDigits (l : ℕ) (I : Type) (j : Fin M) :
    Frame l M I ≃ Duo l (Other j) × Duo l (Option I) :=
  (extractPair l I j).trans ((Equiv.refl _).prodCongr
    ((prepend l I).prodCongr (prepend l I)))

theorem extractSide (x : Side l M I) (j : Fin M) :
    extract l I j x = (fun i => x.1 i.val,x.1 j,x.2) := rfl

theorem rest_pair (x : Frame l M I) (j : Fin M) :
    (extractPair l I j x).1 =
      ((fun i => x.1.1 i.val),(fun i => x.2.1 i.val)) := rfl

theorem active_pair (x : Frame l M I) (j : Fin M) :
    (extractPair l I j x).2 =
      ((x.1.1 j,x.1.2),(x.2.1 j,x.2.2)) := rfl

theorem other_card (j : Fin M) : Fintype.card (Other j) = M-1 := by
  exact (Fintype.card_subtype_compl (fun i => i=j)).trans
    (by rw [Fintype.card_fin,Fintype.card_subtype_eq])

theorem rest_dot (x y : Plane l M) (j : Fin M) :
    dot x y = dot (fun i : Other j => x i.val) (fun i => y i.val) + x j*y j := by
  have he : ∀ i, i ∈ (univ : Finset (Fin M)).erase j ↔ i ≠ j := by simp
  exact (sum_erase_add univ (fun i => x i*y i) (mem_univ j)).symm.trans
    (congrArg (· + x j*y j) (sum_subtype _ he _))

variable [Fintype I]

theorem coords_card (M : ℕ) (I : Type) [Fintype I] :
    Fintype.card (Coordinates M I) = frameDim M (Fintype.card I) := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,frameDim,two_mul]

def pairing (x y : Axis l I) := x.1*y.1 + dot x.2 y.2

def frequency (x : Frame l M I) (j : Fin M) :=
  x.1.1 j*x.2.1 j + dot x.1.2 x.2.2

theorem active_dot (x : Frame l M I) (j : Fin M) :
    dot (extractDigits l I j x).2.1 (extractDigits l I j x).2.2 = frequency x j :=
  dot_prepend (x.1.1 j,x.1.2) (x.2.1 j,x.2.2)

theorem dot_partition (x y : Side l M I) (j : Fin M) :
    dot (glue l (Fin M) I x) (glue l (Fin M) I y) =
      dot (extract l I j x).1 (extract l I j y).1 +
        dot (prepend l I (extract l I j x).2) (prepend l I (extract l I j y).2) := by
  rw [dot_glue,rest_dot x.1 y.1 j,dot_prepend,extractSide,extractSide,add_assoc]

variable [NeZero l]

def full (F : Phase K l) (M : ℕ) (I : Type) [Fintype I] :=
  (chars F (Coordinates M I)).submatrix (chart l M I) (chart l M I)

def back (F : Phase K l) (M : ℕ) (I : Type) [Fintype I] :=
  (dual F (Coordinates M I)).submatrix (chart l M I) (chart l M I)

theorem full_paired (F : Phase K l) :
    full F M I = (paired F (All M I)).submatrix (halves l M I) (halves l M I) := by
  rw [paired_chars,submatrix_submatrix]
  rfl

theorem full_split (F : Phase K l) (j : Fin M) :
    full F M I = (cartesian (paired F (Other j)) (paired F (Option I))).submatrix
      (extractDigits l I j) (extractDigits l I j) := by
  ext x y
  rw [full_paired,submatrix_apply,submatrix_apply,cartesian,of_apply,paired_apply,paired_apply,
      paired_apply,← χ_add]
  congr 1
  change dot (glue l (Fin M) I x.1) (glue l (Fin M) I y.1) +
    dot (glue l (Fin M) I x.2) (glue l (Fin M) I y.2) = _
  rw [dot_partition _ _ j,dot_partition _ _ j]
  exact add_add_add_comm .. 

variable [DecidableEq I]

theorem frame_card (l M : ℕ) (I : Type) [NeZero l] [Fintype I] [DecidableEq I] :
    Fintype.card (Frame l M I) = l^frameDim M (Fintype.card I) := by
  rw [Fintype.card_congr (chart l M I),vec_card,coords_card]

theorem fast_full (F : Phase K l) (M : ℕ) (I : Type) [Fintype I] [DecidableEq I] :
    Fast F (Fintype.card (Frame l M I)) (frameDim M (Fintype.card I)) (full F M I) := by
  rw [frame_card,← coords_card]
  exact (fast_chars F _).reindex (chart l M I) (chart l M I)

theorem fast_back (F : Phase K l) (M : ℕ) (I : Type) [Fintype I] [DecidableEq I] :
    Fast F (Fintype.card (Frame l M I)) (frameDim M (Fintype.card I)) (back F M I) := by
  rw [frame_card,← coords_card]
  exact (fast_dual F _).reindex (chart l M I) (chart l M I)

end BSV2.Appendix
