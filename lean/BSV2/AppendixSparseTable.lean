import BSV2.AppendixIndexedScatter

/-! Compile a support key into one contribution per alphabet letter.
Unused keys have coefficient zero. The powered scatter therefore visits
exactly v^f keys, including unused ones, instead of v^(2f) matrix entries. -/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K X : Type} [CommRing K] [Fintype X] [DecidableEq X] [DecidableEq K] {v : ℕ}

def active (P : Sparse K X) (a : X) (j : X × X) :=
  P.val.2 j = a ∧ P.val.1 j.1 j.2 ≠ 0

instance (P : Sparse K X) (a : X) : DecidablePred (active P a) := by
  intro j
  unfold active
  infer_instance

def decodeKey (s : X ≃ Fin v) (P : Sparse K X) (a : X) : X × X :=
  (topScan (prodCode s s) (active P a)).getD (a,a)

def sparseWeight (s : X ≃ Fin v) (P : Sparse K X) (a : X) : K :=
  let j := decodeKey s P a
  if P.val.2 j = a then P.val.1 j.1 j.2 else 0

omit [Fintype X] in
theorem key_correct (s : X ≃ Fin v) (P : Sparse K X) (i j : X) (h : P.val.1 i j ≠ 0) :
    decodeKey s P (P.val.2 (i,j)) = (i,j) := by
  have hs := topScan_spec (prodCode s s) (active P (P.val.2 (i,j)))
  unfold decodeKey
  cases he : topScan (prodCode s s) (active P (P.val.2 (i,j))) with
  | none => rw [he] at hs; exact (hs (i,j) ⟨rfl,h⟩).elim
  | some a =>
    rw [he] at hs
    exact Prod.ext_iff.mpr (P.property _ _ _ _ hs.1.2 h hs.1.1)

omit [Fintype X] in
theorem key_entry (s : X ≃ Fin v) (P : Sparse K X) (i j a : X) :
    (if (decodeKey s P a).1=i then (1:K) else 0) *
      (sparseWeight s P a * (if (decodeKey s P a).2=j then 1 else 0)) =
      if P.val.2 (i,j)=a then P.val.1 i j else 0 := by
  by_cases h : decodeKey s P a=(i,j)
  · simp [sparseWeight,h]
  · have hz : ¬ ((decodeKey s P a).1=i ∧ (decodeKey s P a).2=j) :=
      fun he => h (Prod.ext he.1 he.2)
    have hp : (if P.val.2 (i,j)=a then P.val.1 i j else 0) = 0 := by
      split
      · next hk =>
        by_contra hn
        exact h (hk ▸ key_correct s P i j hn)
      · rfl
    rw [hp]
    split_ifs <;> simp
    exact (hz (by constructor <;> assumption)).elim

omit [DecidableEq K] [Fintype X] in
theorem power_select (K : Type) [CommRing K] (u : X → X) (f : ℕ) :
    power (select u : Matrix X X K) f = select (pointwise u f) := by
  ext y x
  simp only [power_apply,select,of_apply,prod_ite_zero,mem_univ,forall_const,
    prod_const_one,funext_iff,pointwise,Function.comp_apply]

theorem sparse_factor (s : X ≃ Fin v) (P : Sparse K X) :
    P.val.1 =
      (select (fun a => (decodeKey s P a).1)).transpose *
        (diagonal (sparseWeight s P)*select (fun a => (decodeKey s P a).2)) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [transpose_apply,diagonal_mul,select,of_apply,key_entry,
    Fintype.sum_ite_eq]

def blockWeight (s : X ≃ Fin v) (P : Sparse K X) (f : ℕ) (z : Columns f X) :=
  ∏ i, sparseWeight s P (z i)

def sparseDAG (s : X ≃ Fin v) (P : Sparse K X) (f : ℕ) :
    DAG K (Columns f X) (Columns f X) :=
  scatter ((scan s (fun a => (decodeKey s P a).1)).columns f) (blockWeight s P f)
    (pointwise (fun a => (decodeKey s P a).2) f)

theorem sparse_good (s : X ≃ Fin v) (P : Sparse K X) (f : ℕ) :
    (sparseDAG s P f).Good (power P.val.1 f).mulVec := by
  refine (scatter_good ((scan s (fun a => (decodeKey s P a).1)).columns f)
    (blockWeight s P f) (pointwise (fun a => (decodeKey s P a).2) f)).congr ?_
  intro x y
  rw [sparse_factor s P,power_mulVec,power_mulVec,power_transpose,power_select,
    power_diagonal,power_select]
  simp only [Matrix.mulVec,dotProduct,transpose_apply,select,of_apply,diagonal_apply,
    ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq,scatterFn,blockWeight]

end BSV2.Appendix.Gen
