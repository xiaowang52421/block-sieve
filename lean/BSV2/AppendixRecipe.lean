import BSV2.AppendixPassiveTable

/-!
A fixed expression over Fourier calls, diagonal powers, relabellings and
passive symbols. Its size and all its single-letter tables are independent
of the stage, the selected script and the tensor length. The bound is an
integer expression evaluated on the actual script coefficient.
-/
namespace BSV2.Appendix.Gen
open Matrix Finset Kernel
variable {K X : Type} [CommRing K] {l j : ℕ} [NeZero l] {F : Phase K l}
  [Fintype X] [DecidableEq X] [Nonempty X] {A : Matrix X X K} {α : ℝ}

inductive Recipe {K : Type} [CommRing K] {l : ℕ} [NeZero l] (F : Phase K l) :
    {X : Type} → [Fintype X] → [DecidableEq X] → [Nonempty X] → Matrix X X K → Type 1
| focal : Recipe F F.forwardMatrix
| diag {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (s : X ≃ Fin (Fintype.card X)) (v : X → K) : Recipe F (diagonal v)
| mul {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {A B : Matrix X X K} (p : Recipe F A) (q : Recipe F B) : Recipe F (A*B)
| relabel {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] {A : Matrix X X K}
    (p : Recipe F A) (r s : Y ≃ X) : Recipe F (A.submatrix r s)
| pad {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {A : Matrix X X K} (p : Recipe F A) : Recipe F (padded A)

def scaling (s : X ≃ Fin (Fintype.card X)) (v : X → K) (t : ℕ) : PowerTable K X t :=
  layer (wordCode s t) (fun y => ⟨∏ i, v (y i),some y,0,none⟩)

omit [Nonempty X] in
theorem scaling_good (s : X ≃ Fin (Fintype.card X)) (v : X → K) (t : ℕ) :
    (scaling s v t).Good (power (diagonal v) t).mulVec := by
  refine (layer_good (wordCode s t) (fun y => ⟨∏ i, v (y i),some y,0,none⟩)).congr ?_
  intro x y
  rw [power_diagonal,mulVec_diagonal]
  simp [Gate.run]

namespace Recipe

def charge {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {A : Matrix X X K}
    (R : Recipe F A) (c : ℕ) : ℕ :=
  match R with
  | .focal => c
  | @Recipe.diag _ _ _ _ _ _ _ _ _ .. => 1
  | @Recipe.mul _ _ _ _ _ _ _ _ _ _ _ P Q => Q.charge c + P.charge c
  | @Recipe.relabel _ _ _ _ _ _ _ _ _ _ _ _ _ _ P _ _ => P.charge c
  | @Recipe.pad _ _ _ _ _ _ _ _ _ _ P => P.charge c

theorem charge_le (R : Recipe F A) (c : ℕ) (hc : 1 ≤ c) :
    R.charge c ≤ R.charge 1 * c := by
  induction R with
  | focal => simp [charge]
  | diag => simpa [charge] using hc
  | mul _ _ hp hq => simpa only [charge,add_mul] using add_le_add hq hp
  | relabel _ _ _ h => exact h
  | pad _ h => exact h

variable [DecidableEq K] {T : Template K l}

def table {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {A : Matrix X X K}
    (R : Recipe F A) (T : Template K l) (hA : 2 ≤ T.width) (hW : 1 ≤ T.rows)
    (t : ℕ) : PowerTable K X t :=
  match R with
  | .focal => tensorTable F T hA hW t
  | @Recipe.diag _ _ _ _ _ _ _ _ _ s v => scaling s v t
  | @Recipe.mul _ _ _ _ _ _ _ _ _ _ _ P Q => (Q.table T hA hW t).seq (P.table T hA hW t)
  | @Recipe.relabel _ _ _ _ _ _ _ _ _ _ _ _ _ _ P r s => ((P.table T hA hW t).pre
      (some ∘ (columnsEquiv s t).symm)).post (columnsEquiv r t)
  | @Recipe.pad _ _ _ _ _ _ _ _ _ _ P => passive (P.table T hA hW) t

variable [Fintype K]

theorem correct (R : Recipe F A) (hl : 2 ≤ l) (hj : 1 ≤ j)
    (ht : Valid F j T) (ha : theta j ≤ α) (hα : 0 ≤ α) (t : ℕ) :
    let P := R.table T ht.1 ht.2.1 t
    P.Good (power A t).mulVec ∧
      (P.count:ℝ) ≤ R.charge (coefficient l T)*(Fintype.card X:ℝ)^t*((t:ℝ)+1)^α := by
  induction R generalizing t with
  | focal =>
    simp only [table,charge,Fintype.card_fin]
    exact generated hl hj ht ha t
  | @diag X _ _ _ s v =>
    refine ⟨scaling_good s v t,?_⟩
    change ((Fintype.card X^t : ℕ):ℝ) ≤ (↑(1:ℕ):ℝ)*_ * _
    rw [Nat.cast_one,one_mul,Nat.cast_pow]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by simp) hα)
  | @mul X _ _ _ A B P Q hp hq =>
    refine ⟨((hq t).1.seq (hp t).1).congr
      (fun x i => congrFun (power_mulVec A B t x).symm i),?_⟩
    simp only [table,charge,DAG.seq,Nat.cast_add,add_mul]
    exact add_le_add (hq t).2 (hp t).2
  | @relabel X Y _ _ _ _ _ _ A P r s h =>
    simp only [table,charge,power_submatrix,Fintype.card_congr r]
    exact ⟨(((h t).1.input (columnsEquiv s t).symm).post (columnsEquiv r t)).congr
      (fun x y => congrFun (submatrix_mulVec_equiv _ x _ _).symm y),(h t).2⟩
  | @pad X _ _ _ A P h =>
    refine ⟨passive_good (fun t => (h t).1) t,?_⟩
    simp only [table,charge,passive_count,Nat.cast_sum,← volume_pad,mul_sum,sum_mul]
    apply sum_le_sum
    intro s _
    have hs : s.card ≤ t := (card_le_univ _).trans_eq (Fintype.card_fin _)
    refine (h s.card).2.trans ?_
    gcongr

end Recipe
end BSV2.Appendix.Gen
