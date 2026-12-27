import BSV2.NativeMul

/-! Pack consecutive runs into an extension coefficient, then undo that
packing after the convolution. Inner and outer capacities are checked separately. -/
namespace BSV2.Short
open Finset
variable {E R : Type} [CommRing E] [CommRing R] [Algebra R E]
variable {n c u w : ℕ}

structure Room (u w n c : ℕ) : Prop where
  width : 0 < w
  inner : 2*(w-1) < c
  outer : 2*((u-1)/w) < n

namespace Room
variable (A : Room u w n c) (B : PowerVec R E c)
include A

theorem lower (i j : Fin u) : i.val%w+j.val%w < c := by
  have := Nat.mod_lt i.val A.width
  have := Nat.mod_lt j.val A.width
  have := A.inner
  omega

theorem upper (i j : Fin u) : i.val/w+j.val/w < n := by
  have := Nat.div_le_div_right (c:=w) (show i.val ≤ u-1 by omega)
  have := Nat.div_le_div_right (c:=w) (show j.val ≤ u-1 by omega)
  have := A.outer
  omega

def loc (i : Fin u) : Fin n × Fin c :=
  (⟨i.val/w,by have := A.upper i i; omega⟩,⟨i.val%w,by have := A.lower i i; omega⟩)

def input (x : Fin u → R) := deposit A.loc x

theorem input_cost : Feasible (A.input (R:=R)) u := by
  unfold input
  simpa only [Fintype.card_fin] using deposit_feasible (R:=R) A.loc

def term (_A : Room u w n c) (B : PowerVec R E c) (x : Fin u → R) (i : Fin u) :=
  algebraMap R E (x i) * B.T^(i.val%w)

theorem read_input (x : Fin u → R) (j : Fin n) :
    B.unpack (A.input x) j =
      ∑ i : Fin u, if i.val/w=j.val then A.term B x i else 0 := by
  unfold PowerVec.unpack PowerVec.decode input deposit
  simp only [map_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (A.loc i).2 (mem_univ _)]
  · simp [Prod.ext_iff,loc,Fin.ext_iff,term,apply_ite (algebraMap R E),ite_mul]
  · intro k _ hk
    have he : A.loc i ≠ (j,k) := fun h => hk (congrArg Prod.snd h).symm
    rw [ite_eq_right he,map_zero,zero_mul]

theorem forward (F : Phase E n) (x : Fin u → R) (k : Fin n) :
    dft n F.root (B.unpack (A.input x)) k =
      ∑ i : Fin u, F.χ k (i.val/w) * A.term B x i := by
  unfold dft
  simp only [A.read_input B,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (A.loc i).1 (mem_univ _)]
  · rw [ite_eq_left (show i.val/w=(A.loc i).1.val by rfl)]
    rfl
  · intro j _ hj
    rw [ite_eq_right (show ¬i.val/w=j.val from fun h => hj (Fin.ext h.symm)),mul_zero]

theorem term_product (x y : Fin u → R) (i j : Fin u) (a : Fin c) :
    B.encode (A.term B x i * A.term B y j) a =
      if i.val%w+j.val%w = a.val then x i*y j else 0 := by
  have he : A.term B x i * A.term B y j =
      algebraMap R E (x i*y j) * B.T^(i.val%w+j.val%w) := by
    rw [term,term,map_mul,pow_add]
    ac_rfl
  rw [he, B.encode_scale]
  have hu := B.unit a ⟨_,A.lower i j⟩
  rw [PowerVec.encode,hu,mul_ite,mul_one,mul_zero]
  simp only [Fin.ext_iff, eq_comm (a:=a.val)]

theorem decoded (F : Phase E n) (x y : Fin u → R) (j : Fin n × Fin c) :
    B.bilift (PowerVec.frequencyMul F) (A.input x) (A.input y) j =
    ∑ i : Fin u, ∑ k : Fin u, if i.val/w+k.val/w = j.1.val ∧ i.val%w+k.val%w = j.2.val
      then x i*y k else 0 := by
  simp only [PowerVec.bilift,PowerVec.frequencyMul,PowerVec.pack,A.forward B]
  rw [F.reconstruct _ (fun i : Fin u => i.val/w) (fun i : Fin u => i.val/w)
    (A.term B x) (A.term B y) A.upper]
  simp only [B.encode_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  by_cases h : i.val/w+k.val/w = j.1.val
  · simp only [h,ite_true,true_and,A.term_product]
  · simp [h, PowerVec.encode]

def outIndex (u w : ℕ) (j : Fin n × Fin c) : Option (Fin (2*u)) :=
  if h : j.2.val+w*j.1.val < 2*u then some ⟨_,h⟩ else none

def output (u w : ℕ) (x : Fin n × Fin c → R) :=
  gather (outIndex u w) (fun _ => 1) x

omit A in
theorem output_cost : Feasible (R:=R) (I:=Fin n × Fin c) (output u w) (n*c) := by
  unfold output
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    fold_feasible (R:=R) (outIndex u w (n:=n) (c:=c))

def exactDest (i j : Fin u) : Fin n × Fin c :=
  (⟨_,A.upper i j⟩,⟨_,A.lower i j⟩)

theorem exactDest_eq (i j : Fin u) : outIndex u w (A.exactDest i j) = some (destination (i,j)) := by
  have h : i.val%w+j.val%w + w*(i.val/w+j.val/w) = i.val+j.val := by
    rw [Nat.mul_add]
    have := Nat.mod_add_div i.val w
    have := Nat.mod_add_div j.val w
    omega
  unfold outIndex
  split
  · exact congrArg some (Fin.ext h)
  next hh =>
    unfold exactDest at hh
    simp only at hh
    omega

theorem output_correct (F : Phase E n) (x y : Fin u → R) :
    output u w (B.bilift (PowerVec.frequencyMul F) (A.input x) (A.input y)) =
      linearProduct u x y := by
  funext o
  unfold output gather linearProduct
  simp only [A.decoded B,one_mul]
  have he (j : Fin n × Fin c) :
      (if outIndex u w j = some o then
        ∑ i : Fin u, ∑ k : Fin u, if i.val/w+k.val/w = j.1.val ∧ i.val%w+k.val%w = j.2.val
          then x i*y k else 0
       else 0) =
      ∑ i : Fin u, ∑ k : Fin u,
        if A.exactDest i k = j then (if outIndex u w j = some o then x i*y k else 0) else 0 := by
    by_cases h : outIndex u w j = some o <;> simp [h,Prod.ext_iff,Fin.ext_iff,exactDest]
  simp only [he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_ite_eq_of_mem _ _ (fun j => if outIndex u w j = some o then x i*y k else 0)
    (mem_univ (A.exactDest i k)),A.exactDest_eq]
  simp [Fin.ext_iff,destination]

end Room
end BSV2.Short

