import BSV2.SparseCircuit

/-! Tensor products on arbitrary dependent address grids, with one shared
extension coordinate. Products and their base-ring transposes are explicit. -/
namespace BSV2
open Finset SparseCount
variable {R E X Y Z : Type} [CommRing R] [CommRing E] [Algebra R E]
  {e G : ℕ} {I : Fin G → Type}

namespace PowerVec
variable (B : PowerVec R E e)

def expandMatrix (M : Matrix Y X E) : Matrix (Y × Fin e) (X × Fin e) R :=
  Matrix.of (fun y x => B.rho (M y.1 x.1) y.2 x.2)

theorem rho_zero (i j : Fin e) : B.rho 0 i j = 0 := by simp [rho,encode]

theorem rho_one (i j : Fin e) : B.rho 1 i j = if i=j then 1 else 0 := by
  rw [rho, one_mul,encode,B.unit]

theorem rho_mul (u v : E) (i j : Fin e) :
    (∑ k, B.rho u i k * B.rho v k j) = B.rho (u*v) i j := by
  have h := B.rho_apply u (B.encode (v * B.T^j.val)) i
  rw [B.decode_encode, ← mul_assoc] at h
  exact h

theorem expand_zero {M : Matrix Y X E} (i : Y × Fin e) (j : X × Fin e)
    (h : M i.1 j.1 = 0) : B.expandMatrix M i j = 0 := by
  simp [expandMatrix,h,rho_zero]

theorem expand_one [DecidableEq X] :
    B.expandMatrix (1 : Matrix X X E) = 1 := by
  ext i j
  rw [expandMatrix,Matrix.of_apply,Matrix.one_apply,Matrix.one_apply]
  by_cases h : i.1=j.1
  · simp [h,Prod.ext_iff,rho_one]
  · simp [h,Prod.ext_iff,rho_zero]

theorem expand_mul [Fintype Y] (M : Matrix Z Y E) (N : Matrix Y X E) :
    B.expandMatrix (M*N) = B.expandMatrix M * B.expandMatrix N := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [expandMatrix,Matrix.of_apply,B.rho_mul]
  rw [Matrix.mul_apply,rho,sum_mul,encode_sum]
  rfl

theorem expanded_action [Fintype X] (M : Matrix Y X E) (x : X × Fin e → R) :
    (B.expandMatrix M).mulVec x = B.pack (M.mulVec (B.unpack x)) := by
  funext i
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,pack,Matrix.mulVec,dotProduct,encode_sum]
  refine sum_congr rfl fun j _ => ?_
  exact B.rho_apply (M i.1 j) (fun r => x (j,r)) i.2

end PowerVec

namespace Tensor
abbrev Family (I : Fin G → Type) (E : Type) := ∀ i, Matrix (I i) (I i) E

def product (P : Family I E) : Matrix (Address I) (Address I) E :=
  Matrix.of (fun y x => ∏ i, P i (y i) (x i))

theorem product_apply (P : Family I E) (x y : Address I) :
    product P y x = ∏ i, P i (y i) (x i) := rfl

theorem component_live (P : Family I E) (x y : Address I) (h : product P y x ≠ 0)
    (i : Fin G) : P i (y i) (x i) ≠ 0 :=
  fun hz => h (prod_eq_zero (mem_univ i) hz)

section Finite
variable [∀ i, Fintype (I i)]

theorem product_mul (P Q : Family I E) :
    product (fun i => P i * Q i) = product P * product Q := by
  ext y x
  simp only [product_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum (fun i a => P i (y i) a * Q i a (x i))]
  simp only [prod_mul_distrib]

variable [∀ i, DecidableEq (I i)]

omit [∀ i, Fintype (I i)] in
theorem product_one : product (I:=I) (fun _ => (1:Matrix _ _ E)) = 1 := by
  ext y x
  simp only [product_apply, Matrix.one_apply,Fintype.prod_ite_zero,prod_const_one,funext_iff]

def onlyOn (J : Finset (Fin G)) (P : Family I E) : Family I E :=
  fun i => if i ∈ J then P i else 1

def partialOp (P : Family I E) (J : Finset (Fin G)) := product (onlyOn J P)

theorem restrict_mul (P Q : Family I E) (J : Finset (Fin G)) :
    partialOp (fun i => P i * Q i) J = partialOp P J * partialOp Q J := by
  unfold partialOp
  rw [← product_mul]
  congr 1
  funext i
  by_cases hi : i ∈ J <;> simp [onlyOn,hi]

theorem product_split (P : Family I E) (J : Finset (Fin G)) :
    product P = partialOp P Jᶜ * partialOp P J := by
  unfold partialOp
  rw [← product_mul]
  congr 1
  funext i
  by_cases h : i ∈ J <;> simp [onlyOn,h]

theorem product_flip (P : Family I E) (J : Finset (Fin G)) :
    product P = partialOp P J * partialOp P Jᶜ := by
  simpa only [compl_compl] using product_split P Jᶜ

omit [∀ i, Fintype (I i)] in
theorem all (P : Family I E) : partialOp P univ = product P := by
  unfold partialOp
  congr 1
  funext i
  simp [onlyOn]

omit [∀ i, Fintype (I i)] in
theorem fixed {J : Finset (Fin G)} {P : Family I E} {x y : Address I}
    (h : partialOp P J y x ≠ 0) (i : Fin G) (hi : i ∉ J) :
    y i = x i := by
  have h₁ := component_live (onlyOn J P) x y h i
  by_contra! hv
  simp [onlyOn,hi,hv] at h₁

/-- Membership in S is unchanged by arbitrary updates confined to J. -/
def Whole (J : Finset (Fin G)) (S : Finset (Address I)) :=
  ∀ x y : Address I, (∀ i ∉ J, x i = y i) → (x ∈ S ↔ y ∈ S)

omit [∀ i, DecidableEq (I i)] in
theorem whole_univ (J : Finset (Fin G)) : Whole (I:=I) J univ :=
  fun _ _ _ => iff_of_true (mem_univ _) (mem_univ _)

omit [∀ i, DecidableEq (I i)] in
theorem whole_hits (w : ∀ i, I i → ℤ) (J : Finset (Fin G)) (ell : ℕ) :
    Whole Jᶜ (hits w J ell) := by
  intro x y h
  have he : score w J x = score w J y := sum_congr rfl fun i hi => by rw [h i (by simpa)]
  simp [hits,above,he]

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem Whole.stable {S : Finset (Address I)} {J : Finset (Fin G)}
    (h : Whole J S) {P : Pairs I} (hc : confined P J) :
    SparseCount.stable P S := fun z a b => h _ _ (fun _ hi => decode_fixed hc z a b hi)

end Finite
end Tensor
end BSV2

