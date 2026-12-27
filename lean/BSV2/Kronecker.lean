import BSV2.Reduction

/-! Bivariate flattening with radix 2e. Each output block is reduced separately. -/
namespace BSV2.Kronecker
open Finset
variable {E R : Type} [CommRing E] [CommRing R] [Algebra R E]
variable {s e u : ℕ}

def flat (ij : Fin s × Fin e) : Fin (2*e*s) :=
  ⟨ij.2.val + 2*e * ij.1.val, by
    have h := Nat.mul_le_mul_left (2*e) (show ij.1.val+1 ≤ s from ij.1.isLt)
    rw [Nat.mul_succ] at h
    omega⟩

def block (k : Fin (2*s)) (a : Fin (2*e)) : Fin (2*(2*e*s)) :=
  ⟨a.val + 2*e * k.val, by
    have h := Nat.mul_le_mul_left (2*e) (show k.val+1 ≤ 2*s from k.isLt)
    rw [Nat.mul_succ] at h
    rw [show 2*(2*e*s)=2*e*(2*s) by ring]
    omega⟩

theorem no_wrap (i j : Fin s × Fin e) (k : Fin (2*s)) (a : Fin (2*e)) :
    (flat i).val+(flat j).val = (block k a).val ↔
      i.1.val+j.1.val=k.val ∧ i.2.val+j.2.val=a.val := by
  change i.2.val+2*e*i.1.val + (j.2.val+2*e*j.1.val) = a.val+2*e*k.val ↔ _
  have hp : 0 < 2*e := Nat.zero_lt_of_lt a.isLt
  constructor
  · intro he
    have hh : i.2.val+j.2.val+2*e*(i.1.val+j.1.val) = a.val+2*e*k.val := by
      rw [Nat.mul_add]; omega
    have h1 := (Nat.div_mod_unique hp).mpr ⟨hh,by omega⟩
    have h2 := (Nat.div_mod_unique (d:=k.val) hp).mpr ⟨rfl,a.isLt⟩
    exact ⟨h1.1.symm.trans h2.1,h1.2.symm.trans h2.2⟩
  · rintro ⟨h₁,h₂⟩
    rw [← h₁, ← h₂,Nat.mul_add]
    omega

theorem deposited_product {I J : Type} [Fintype I] [Fintype J]
    (f : I → Fin u) (g : J → Fin u) (x : I → R) (y : J → R) (k : Fin (2*u)) :
    linearProduct u (deposit f x) (deposit g y) k =
      ∑ i, ∑ j, if (f i).val+(g j).val=k.val then x i*y j else 0 := by
  let c (i j : Fin u) : R := if i.val+j.val=k.val then 1 else 0
  calc
    _ = ∑ i, deposit f x i * ∑ j, deposit g y j * c i j := by
      simp only [linearProduct,c,mul_sum,mul_ite,mul_one,mul_zero]
    _ = _ := by
      rw [deposit_sum f x]
      refine sum_congr rfl fun i _ => ?_
      rw [deposit_sum g y,mul_sum]
      simp only [c,mul_ite,mul_one,mul_zero]

def packed (x y : Fin s × Fin e → R) :=
  linearProduct (2*e*s) (deposit flat x) (deposit flat y)

def cell (x y : Fin s × Fin e → R) (k : Fin (2*s)) (a : Fin (2*e)) :=
  packed x y (block k a)

variable (B : PowerVec R E e)

theorem cell_evaluation (x y : Fin s × Fin e → R) (k : Fin (2*s)) :
    ∑ a : Fin (2*e), algebraMap R E (cell x y k a)*B.T^a.val =
      linearProduct s (B.unpack x) (B.unpack y) k := by
  let W (i j : Fin s × Fin e) (a : Fin (2*e)) : E :=
    if i.1.val+j.1.val=k.val ∧ i.2.val+j.2.val=a.val then
      algebraMap R E (x i*y j) * B.T^a.val else 0
  have he (a : Fin (2*e)) :
      algebraMap R E (cell x y k a)*B.T^a.val = ∑ i, ∑ j, W i j a := by
    unfold cell packed W
    rw [deposited_product]
    simp only [no_wrap,map_sum,apply_ite (algebraMap R E),map_zero,sum_mul,ite_mul,zero_mul]
  have collapse (i j : Fin s × Fin e) :
      (∑ a, W i j a) = if i.1.val+j.1.val=k.val then
        (algebraMap R E (x i)*B.T^i.2.val)*(algebraMap R E (y j)*B.T^j.2.val) else 0 := by
    let d : Fin (2*e) := ⟨i.2.val+j.2.val,by omega⟩
    rw [sum_eq_single_of_mem d (mem_univ _)]
    · simp only [W,d,and_true,map_mul,pow_add]
      split_ifs <;> first | rfl | ac_rfl
    · intro a _ ha
      have h : i.2.val+j.2.val ≠ a.val := fun hh => ha (Fin.ext hh.symm)
      simp [W,h]
  calc
    _ = ∑ i, ∑ j, ∑ a, W i j a := by
      simp only [he]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      simp only [collapse,Fintype.sum_prod_type, linearProduct,PowerVec.unpack,PowerVec.decode]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      by_cases h : i.val+j.val=k.val
      · simp only [h,ite_true]
        rw [sum_mul]
        simp only [mul_sum]
      · simp [h]

theorem cost [Nontrivial R] (he : 0 < e) {g g' : ℕ}
    (hm : Bilinear (R:=R) (linearProduct (2*e*s)) g)
    (hr : Bilinear (R:=R) (linearProduct (2*e)) g') :
    Bilinear (B.bilift (linearProduct s)) (g+2*(s*e)+2*s*(2*g'+2*e)) := by
  have hd := deposit_feasible (R:=R) (@flat s e)
  rw [Fintype.card_prod, Fintype.card_fin,Fintype.card_fin] at hd
  have hq := (B.general_reduction he (show e<2*e by omega) hr).replicate (J:=Fin (2*s))
  rw [Fintype.card_fin] at hq
  have hq' := hq.input (fun j : Fin (2*s) × Fin (2*e) => block j.1 j.2)
  refine ((hm.sandwich hd hd hq').mono (by omega)).congr ?_
  intro x y i
  change B.evaluate (cell x y i.1) i.2 = B.encode (linearProduct s (B.unpack x) (B.unpack y) i.1) i.2
  rw [B.evaluate_sum (by omega), cell_evaluation]

end BSV2.Kronecker

