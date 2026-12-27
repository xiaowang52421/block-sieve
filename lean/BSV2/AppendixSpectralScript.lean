import BSV2.AppendixPencilScript

/-!
Any recovery matrix depending on the sum of the single-column keys is
realized by a fixed script. Fourier expansion on the *fixed* key space
turns each character into the tensor power of a sparse diagonal matrix.
This removes the need for a variable-width address oracle.
-/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K E X J D : Type} [CommRing K] [CommRing E] [Algebra K E]
  [Fintype X] [DecidableEq X] [Fintype J] [Fintype D]
  {l c M : ℕ} [NeZero l] {F : Phase K l}

omit [NeZero l] in
theorem scale_columns (F : Phase K l) (B : PowerVec K E c) (J : Type) [Fintype J]
    (a : X → K) :
    Built F B (I:=J) (O:=J) (X:=X)
      (fun _ => perCell (fun z => algebraMap K E (∏ i, a (z i)))) 0 := by
  have hm := along_script (I:=J) B (thin_diagonal F a)
  rw [mul_zero] at hm
  apply hm.congr
  intro f x p
  rw [along,Spectrum.extend,power_map,power_diagonal]
  have he : (diagonal (fun y : Columns f X => ∏ i, a (y i))).map (algebraMap K E) =
      diagonal (fun y => algebraMap K E (∏ i, a (y i))) := by
    ext y z
    simp only [Matrix.map_apply,diagonal_apply]
    split <;> simp
  rw [he,mulVec_diagonal]
  rfl

omit [Fintype X] [DecidableEq X] in
theorem character_fold (F : Phase K l) (κ : X → Plane l M)
    (u : Plane l M) {f : ℕ} (x : Columns f X) :
    (∏ i, χ F (dot (κ (x i)) u)) = χ F (dot (modes κ x) u) := by
  rw [← χ_sum]
  congr 1
  simp only [modes,dot,Finset.sum_apply,sum_mul]
  rw [sum_comm]

theorem tone (F : Phase K l) (B : PowerVec K E c) (J : Type) [Fintype J]
    (κ : X → Plane l M) (u : Plane l M) :
    Built F B (I:=J) (O:=J) (X:=X) (fun _ =>
      perCell (fun z => χ (mapPhase (algebraMap K E) F) (dot (modes κ z) u))) 0 :=
  (scale_columns F B J (fun y => χ F (dot (κ y) u))).congr
    fun _ _ _ => by rw [perCell,perCell,character_fold,χ_map]

theorem product_script (F : Phase K l) (B : PowerVec K E c) (J : Type) [Fintype J]
    (κ : X → Plane l M) :
    Built F B (I:=J) (O:=J) (X:=X) (fun _ =>
      perCell (phaseProduct (mapPhase (algebraMap K E) F) ∘ modes κ)) 0 :=
  (scale_columns F B J (fun y => phaseProduct F (κ y))).congr
    fun _ _ _ => by rw [perCell,perCell,Function.comp_apply,← product_modes,product_map]

theorem frequency_mixer (F : Phase K l) (B : PowerVec K E c) (κ : X → Plane l M)
    (R : Plane l M → Matrix D J E) :
    Built F B (I:=J) (O:=D) (X:=X) (fun _ => mix (R ∘ modes κ)) 0 := by
  let G := mapPhase (algebraMap K E) F
  let H := fun u : Plane l M => Matrix.of (fun (i : D) (j : J) =>
    idft G (fun k => R k i j) u)
  let g : Plane l M → BatchMap E X J D := fun u _ x =>
    perCell (fun z => χ G (dot (modes κ z) u)) (mix (fun _ => H u) x)
  have h := Built.sum_free g (fun u => (const_mix F B X (H u)).seq (tone F B D κ u))
  refine h.congr ?_
  intro f x p
  simp only [g,perCell,mix,Matrix.mulVec,dotProduct,column,Function.comp_apply,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [H,of_apply,← mul_assoc,← sum_mul]
  exact congrArg (· * x (j,p.2)) (congrFun (dft_idft G (fun k => R k p.1 j)) (modes κ p.2))

end BSV2.Appendix.Gen
