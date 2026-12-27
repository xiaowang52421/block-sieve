import BSV2.Pairs
import BSV2.SparseCountCodes

/-! Every canonical shear successor has coefficient one on its extension
block. This is a statement about the actual expanded step matrix. -/
namespace BSV2.RAM.Main.Job.WideJob
open BSV2.SparseCount BSV2.Tensor

theorem section_pairEntry_lower {X : Type} (P : Pairing X) (x : X) :
    pairEntry P (lower P x) x := by
  unfold pairEntry
  have hl : P.split (lower P x) = ⟨(P.split x).1, ⟨0, by positivity⟩⟩ :=
    P.split.apply_symm_apply _
  rw [hl]
  exact ⟨rfl, Nat.zero_le _⟩

theorem section_pairEntry_link {G : ℕ} {I : Fin G → Type} (P : Pairs I)
    {x y : Address I} (h : (pairPlan P).link x y) (i : Fin G) :
    pairEntry (P i) (y i) (x i) := by
  obtain hi | hi := (Layer.shear_link (show (pairPlan P).shear=true from rfl) x y).mp h i
  · rw [hi]
    exact ⟨rfl, le_rfl⟩
  · rw [hi.1]
    exact section_pairEntry_lower (P i) (x i)

variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
  {G e : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem section_shear_link_entry (W : PowerVec R E e) (P : Pairs I)
    {x y : Address I} (h : (pairPlan P).link x y) (j k : Fin e) :
    (shearStep P W).act (y,j) (x,k) = if j=k then 1 else 0 := by
  have hp : product (pairFamily (E:=E) P) y x = 1 := by
    simp only [product_apply, pairFamily, pairOp, Matrix.of_apply,
      section_pairEntry_link P h, ite_true, Finset.prod_const_one]
  change W.rho (product (pairFamily P) y x) j k = _
  rw [hp, W.rho_one]

theorem section_shear_choice_entry (W : PowerVec R E e) (P : Pairs I)
    {β : ℕ} {x : Address I} {c : Code G β} (hc : c ∈ choices (pairPlan P) β x)
    (j k : Fin e) :
    (shearStep P W).act (next (pairPlan P) x c,j) (x,k) =
      if j=k then 1 else 0 :=
  section_shear_link_entry W P (mem_choices.mp hc).1.2.1 j k

end BSV2.RAM.Main.Job.WideJob


