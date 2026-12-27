import BSV2.GridCircuit
import BSV2.AppendixGridEncoding

/-! Extend a finite family by singleton axes. -/
namespace BSV2.Tensor.Padding
open Finset SparseCount

variable {g G : ℕ} {I : Fin g → Type}

def Axis (I : Fin g → Type) (j : Fin G) : Type :=
  if h : j.val < g then I ⟨j.val,h⟩ else PUnit

noncomputable instance axisFintype [∀ i, Fintype (I i)] (j : Fin G) :
    Fintype (Axis I j) := by
  classical
  unfold Axis
  split <;> infer_instance

noncomputable instance axisDecEq [∀ i, DecidableEq (I i)] (j : Fin G) :
    DecidableEq (Axis I j) := by
  classical
  unfold Axis
  split <;> infer_instance

def axisEquiv (j : Fin G) (h : j.val < g) : Axis I j ≃ I ⟨j.val,h⟩ :=
  Equiv.cast (by simp [Axis,h])

theorem axisSubsingleton (j : Fin G) (h : ¬ j.val < g) :
    Subsingleton (Axis I j) := by
  simp only [Axis,h,↓reduceDIte]
  infer_instance

variable (hg : g ≤ G)

def liftPoint (x : Address I) : Address (Axis I : Fin G → Type) :=
  fun j => if h : j.val < g then (axisEquiv (I:=I) j h).symm (x ⟨j.val,h⟩)
    else cast (by simp [Axis,h]) PUnit.unit

def lowerPoint (y : Address (Axis I : Fin G → Type)) : Address I :=
  fun i => axisEquiv (I:=I) (Fin.castLE hg i) i.isLt (y (Fin.castLE hg i))

theorem liftPoint_old (x : Address I) (i : Fin g) :
    liftPoint (G:=G) x (Fin.castLE hg i) =
      (axisEquiv (I:=I) (Fin.castLE hg i) i.isLt).symm (x i) := by
  simp only [liftPoint,show (Fin.castLE hg i).val < g from i.isLt,↓reduceDIte]
  rfl

theorem lower_lift (x : Address I) : lowerPoint hg (liftPoint (G:=G) x) = x := by
  funext i
  unfold lowerPoint
  rw [liftPoint_old hg,Equiv.apply_symm_apply]

theorem lift_lower (y : Address (Axis I : Fin G → Type)) :
    liftPoint (lowerPoint hg y) = y := by
  funext j
  by_cases h : j.val < g
  · let i : Fin g := ⟨j.val,h⟩
    have he : Fin.castLE hg i = j := Fin.ext rfl
    rw [← he,liftPoint_old hg]
    exact (axisEquiv (I:=I) (Fin.castLE hg i) i.isLt).symm_apply_apply _
  · exact @Subsingleton.elim _ (axisSubsingleton j h) _ _

def addressEquiv : Address I ≃ Address (Axis I : Fin G → Type) :=
  ⟨liftPoint,lowerPoint hg,lower_lift hg,lift_lower hg⟩

theorem volume (hg : g ≤ G) [∀ i, Fintype (I i)] :
    Fintype.card (Address (Axis I : Fin G → Type)) = Fintype.card (Address I) :=
  (Fintype.card_congr (addressEquiv (I:=I) hg)).symm

def support [DecidableEq (Address (Axis I : Fin G → Type))]
    (S : Finset (Address I)) : Finset (Address (Axis I : Fin G → Type)) :=
  S.image (liftPoint (G:=G))

theorem mem_support [DecidableEq (Address (Axis I : Fin G → Type))]
    (S : Finset (Address I)) (y : Address (Axis I : Fin G → Type)) :
    y ∈ support (G:=G) S ↔ lowerPoint hg y ∈ S := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rwa [lower_lift]
  · intro h
    exact mem_image.mpr ⟨_,h,lift_lower hg y⟩

theorem support_card (hg : g ≤ G) [DecidableEq (Address (Axis I : Fin G → Type))]
    (S : Finset (Address I)) : (support (G:=G) S).card = S.card := by
  apply card_image_of_injective
  exact (addressEquiv (I:=I) hg).injective

end BSV2.Tensor.Padding



