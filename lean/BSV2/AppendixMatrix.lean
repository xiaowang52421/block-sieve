import BSV2.AppendixTwist

/-!
All shifts and all auxiliary rows run in parallel. A single affine matrix
pencil, repeated b times, is diagonal with exactly the required predictions.
The row labels are a product, so no input row is reused as scratch space.
-/
namespace BSV2.Appendix
open Finset Matrix
variable {K E J : Type} [CommRing K] [CommRing E] {l M b : ℕ}

noncomputable def terms (l M : ℕ) := Fintype.card (Term l M)
abbrev Copies (l M b : ℕ) := Plane b (terms l M)
abbrev Rows (l M b : ℕ) := Copies l M b × Plane l M

noncomputable def rowCount (l M b : ℕ) := b^(terms l M)*l^M

variable [NeZero l] [NeZero b]

theorem rows_card (l M b : ℕ) [NeZero l] [NeZero b] :
    Fintype.card (Rows l M b) = rowCount l M b := by
  rw [Fintype.card_prod,plane_card,plane_card]
  rfl

def matrixPencil (F : Phase E l) (B : Input l M → Matrix J J E) (k : Plane l M) :=
  Matrix.of fun i j => pencil F (fun u => B u i j) k

omit [NeZero b] in
theorem exists_matrixPencil (F : Phase E l) (A : Plane l M → Matrix J J E)
    (h : ∀ i j, Affine F (fun k => A k i j)) :
    ∃ B : Input l M → Matrix J J E, ∀ k, matrixPencil F B k = A k := by
  choose c hc using h
  refine ⟨fun u => Matrix.of fun i j => c i j u, fun k => ?_⟩
  ext i j
  exact hc i j k

omit [NeZero b] in
theorem affine_amplifier [Fintype J] [LinearOrder J]
    (F : Phase E l) (G : Phase E b) (a : J → ZMod b → Plane l M → E)
    (ha : ∀ i r, Affine F (a i r)) (x y : Vec b J) :
    Affine F (fun k => amplifier G (fun i r => a i r k) x y) := by
  simp only [amplifier,Matrix.sum_apply]
  refine Affine.sum univ _ fun i _ => ?_
  simp only [twist,of_apply]
  by_cases h : x+bump b i=y
  · simp only [ite_eq_left h]
    exact (ha i (x i)).scale _
  · simp only [ite_eq_right h]
    exact Affine.zero .. 

theorem one_shift (F : Phase K l) (G : Phase E b) (π : K →+* E)
    (hM : 0 < M) (hb : span M+1 ≤ b) (β : Plane l M) :
    ∃ A : Plane l M → Matrix (Copies l M b) (Copies l M b) E,
      (∀ x y, Affine (mapPhase π F) (fun k => A k x y)) ∧
      ∀ k, (A k)^b = π (predictor F β k) • (1 : Matrix (Copies l M b) (Copies l M b) E) := by
  obtain ⟨c,hc,hp⟩ := predictor_factors F hM hb β
  let e : Fin (terms l M) ≃ Term l M := (Fintype.equivFin (Term l M)).symm
  let a := fun i r k => π (c (e i) r k)
  refine ⟨fun k => amplifier G (fun i r => a i r k),
    affine_amplifier (mapPhase π F) G a (fun i r => (hc (e i) r).map π),fun k => ?_⟩
  rw [amplifier_power,← hp]
  simp only [map_sum,map_prod,a]
  rw [Equiv.sum_comp e (fun t => ∏ r, π (c t r k))]

theorem matrix_predictor (F : Phase K l) (G : Phase E b) (π : K →+* E)
    (hM : 0 < M) (hb : span M+1 ≤ b) :
    ∃ B : Input l M → Matrix (Rows l M b) (Rows l M b) E,
      ∀ k, (matrixPencil (mapPhase π F) B k)^b =
        diagonal (fun r : Rows l M b => π (predictor F r.2 k)) := by
  choose A ha hp using one_shift F G π hM hb
  let P : Plane l M → Matrix (Rows l M b) (Rows l M b) E :=
    fun k => blockDiagonal (fun β => A β k)
  have hP : ∀ x y, Affine (mapPhase π F) (fun k => P k x y) := by
    intro x y
    simp only [P,blockDiagonal_apply]
    by_cases h : x.2 = y.2
    · simp only [ite_eq_left h]
      exact ha .. 
    · simp only [ite_eq_right h]
      exact Affine.zero .. 
  obtain ⟨B,hB⟩ := exists_matrixPencil _ _ hP
  refine ⟨B,fun k => ?_⟩
  rw [hB]
  unfold P
  rw [← blockDiagonal_pow]
  ext ⟨x,β⟩ ⟨y,γ⟩
  simp only [blockDiagonal_apply,Pi.pow_apply,hp,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    diagonal_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

end BSV2.Appendix
