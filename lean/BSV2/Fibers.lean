import BSV2.Tensor

/-! Complete sets of fibres can be processed in isolation. When transposing
a thin restriction, charge only for the retained outputs. -/
namespace BSV2
open Finset Coding Row
variable {R E X : Type} [CommRing R] [CommRing E] [Algebra R E] {a b c e G : ℕ}

namespace Row
variable [Fintype X] [DecidableEq X]

def Closed (M : Matrix X X R) (S : Finset X) :=
  ∀ i j, M i j ≠ 0 → (i ∈ S ↔ j ∈ S)

omit [Fintype X] [DecidableEq X] in
theorem Closed.transpose {M : Matrix X X R} {S : Finset X} (h : Closed M S) :
    Closed M.transpose S := fun i j hm => (h j i hm).symm

theorem Closed.apply {M : Matrix X X R} {S : Finset X} (h : Closed M S) (x : X → R) :
    M.mulVec (pick S x) = selected M S x := by
  funext i
  unfold Matrix.mulVec dotProduct selected
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    apply sum_congr rfl
    intro j _
    by_cases hm : M i j = 0
    · simp [hm]
    · rw [pick,ite_eq_left ((h _ _ hm).mp hi)]
  · rw [ite_eq_right hi]
    apply sum_eq_zero
    intro j _
    by_cases hm : M i j = 0
    · simp [hm]
    · rw [pick,ite_eq_right (mt (h _ _ hm).mpr hi),mul_zero]

theorem Closed.compose {M : Matrix X X R} {S : Finset X} (h : Closed M S)
    (N : Matrix X X R) (x : X → R) :
    selected M S (selected N S x) = selected (M*N) S x := by
  rw [← h.apply]
  have hsel : selected N S x = pick S (N.mulVec x) := rfl
  rw [hsel,pick_cancel,h.apply]
  unfold selected
  funext i
  rw [Matrix.mulVec_mulVec]

theorem selected_comp {M N : Matrix X X R} {S : Finset X}
    (h : Closed M S) (hf : Feasible (selected M S) a) (hg : Feasible (selected N S) b) :
    Feasible (selected (M*N) S) (b+a) :=
  (hg.seq hf).congr fun x => congrFun (h.compose N x)

theorem partial_after_full {M N : Matrix X X R} {S : Finset X}
    (hf : Feasible (selected M S) a) (hg : Feasible N.mulVec b) :
    Feasible (selected (M*N) S) (b+a) :=
  (hg.seq hf).congr fun x i => by simp only [selected, Matrix.mulVec_mulVec]

def inject (S : Finset X) (x : ↥S → R) (i : X) := if h : i ∈ S then x ⟨i,h⟩ else 0

theorem inject_pair (S : Finset X) (x : ↥S → R) (y : X → R) :
    pairing (fun i : ↥S => y i.val) x = pairing y (inject S x) := by
  unfold pairing
  rw [← sum_subset (subset_univ S) (f:=fun i => y i*inject S x i)
    (fun i _ hi => by simp [inject,hi]), ← sum_attach S]
  refine sum_congr rfl fun i _ => ?_
  rw [inject,dite_eq_left i.property]

theorem thin_transpose {M : Matrix X X R} {S : Finset X} (h : Closed M S)
    (hf : Feasible (selected M S) a) :
    Feasible (selected M.transpose S) (2*a+S.card) := by
  have hg : Feasible (fun x => fun i : ↥S => M.mulVec x i.val) a := by
    exact (hf.post Subtype.val).congr fun x i => by rw [selected,ite_eq_left i.property]
  have ht := hg.transpose (g:=fun y => M.transpose.mulVec (inject S y))
    (fun x y => (inject_pair S y (M.mulVec x)).trans (by
      rw [pairing_swap, ← transpose_pair, pairing_swap]))
  rw [Fintype.card_coe] at ht
  refine (ht.input (fun i : ↥S => i.val)).congr ?_
  intro x i
  have he : inject S (x ∘ Subtype.val) = pick S x := by
    funext j
    by_cases hj : j ∈ S <;> simp [inject,pick,hj]
  rw [he,h.transpose.apply]

theorem all_output {M : Matrix X X R} (h : Feasible (selected M univ) a) :
    Feasible M.mulVec a :=
  h.congr (fun _ _ => by simp [selected])

end Row

namespace Tensor
open SparseCount
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable (B : PowerVec R E e) (A : Family I E)

omit [∀ i, Fintype (I i)] in
theorem keeps {J : Finset (Fin G)} {S : Finset (Address I)} (hs : Whole J S) :
    Closed (B.expandMatrix (partialOp A J)) (strip e S) := by
  intro x y h
  have he : partialOp A J x.1 y.1 ≠ 0 := mt (B.expand_zero _ _) h
  simpa only [strip_mem] using hs x.1 y.1 (fixed he)

def Dense (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ J S, Whole J S → Feasible (selected (B.expandMatrix (partialOp A J)) (strip e S))
    (F S.card J.card)

def both (e : ℕ) (F : ℕ → ℕ → ℕ) (V d : ℕ) := 2*F V d + V*e

variable {F : ℕ → ℕ → ℕ}

theorem full_cost (h : Dense B A F) :
    Feasible (B.expandMatrix (product A)).mulVec (both e F (Fintype.card (Address I)) G) := by
  have hx := h _ _ (whole_univ univ)
  rw [all,card_univ,card_univ,Fintype.card_fin] at hx
  have hu : strip e (univ : Finset (Address I)) = univ := by ext; simp [strip_mem]
  rw [hu] at hx
  exact (all_output hx).mono (by unfold both;omega)

theorem scan_cost (h : Dense B A F) :
    Scannable (B.expandMatrix (product A)) (both e F) := by
  intro w ell d j hd hj
  let J := chunk G d j
  have hJ : J.card=d := chunk_card hd hj
  have hg : (Jᶜ).card=G-d := by rw [card_compl,Fintype.card_fin,hJ]
  have ht := h _ _ (whole_hits w J ell)
  have hx := h _ _ (whole_univ J)
  have hu : strip e (univ : Finset (Address I)) = univ := by ext; simp [strip_mem]
  rw [hu,card_univ,hJ] at hx
  rw [hg] at ht
  rw [product_split A J,B.expand_mul]
  exact (partial_after_full ht (all_output hx)).mono (by unfold scan both J at *; omega)

theorem scan_cost_transpose (h : Dense B A F) :
    Scannable (B.expandMatrix (product A)).transpose (both e F) := by
  intro w ell d j hd hj
  let J := chunk G d j
  have hJ : J.card=d := chunk_card hd hj
  have hg : (Jᶜ).card=G-d := by rw [card_compl,Fintype.card_fin,hJ]
  have ht := thin_transpose (keeps B A (whole_hits w J ell)) (h _ _ (whole_hits w J ell))
  have hx := thin_transpose (keeps B A (whole_univ J)) (h _ _ (whole_univ J))
  have hu : strip e (univ : Finset (Address I)) = univ := by ext; simp [strip_mem]
  rw [strip_size,hu,card_univ,hJ] at hx
  rw [strip_size,hg] at ht
  rw [product_flip A J,B.expand_mul, Matrix.transpose_mul]
  exact partial_after_full ht (all_output hx)

end Tensor
end BSV2

