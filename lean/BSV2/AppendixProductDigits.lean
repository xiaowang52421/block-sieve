import BSV2.AppendixProductFFT

/-! Direct packing and the two possible destinations contributing
to each output coefficient, with no table of monomial places. -/
namespace BSV2.Appendix.Product
open Finset
variable {u n c k l t d i m w q r : ℕ}
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {p j a A : ℕ}

def expand (u w n : ℕ) (X : Grid R) (i d : ℕ) :=
  if d<w then pad u (X (i/n)) (d+w*(i%n)) else 0

theorem quotient_digit (hw : 0<w) :
    i/w=j ∧ i%w=d ↔ d<w ∧ i=d+w*j := by
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨Nat.mod_lt _ hw,(Nat.mod_add_div ..).symm⟩
  · rintro ⟨hd,rfl⟩
    rw [Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt hd,zero_add,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hd]
    exact ⟨rfl,rfl⟩

theorem expand_input (H : Short.Room u w n c) (X : Grid R) (p : ℕ)
    (i : Fin n) (d : Fin c) :
    expand u w n X (p*n+i.val) d.val = H.input (takeAt u (X p)) (i,d) := by
  have h := Nat.zero_lt_of_lt i.isLt
  rw [expand,mul_comm p n,Nat.mul_add_div h,Nat.div_eq_of_lt i.isLt,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]
  simp only [Short.Room.input,deposit,Short.Room.loc,Prod.ext_iff,Fin.ext_iff,
    quotient_digit H.width,takeAt]
  by_cases hd : d.val<w
  · rw [ite_eq_left hd]
    simp only [hd,true_and]
    have e := congrFun (coefficient_eq_collect u (takeAt u (X p))) (d.val+w*i.val)
    simp only [coefficient,takeAt] at e
    rw [← e,pad]
    split <;> rfl
  · simp [hd]

theorem split_digit (hw : 0<w) (hc : c≤2*w) (hd : d<c) :
    d+w*j=i ↔ (j=i/w ∧ d=i%w) ∨ (0 < i/w ∧ j=i/w-1 ∧ d=i%w+w) := by
  by_cases ha : d<w
  · have h : d+w*j=i ↔ j=i/w ∧ d=i%w := by
      rw [eq_comm (a:=j),eq_comm (a:=d),quotient_digit hw,and_iff_right ha,eq_comm]
    omega
  have h' : d+w*j=i ↔ j+1=i/w ∧ d-w=i%w := by
    rw [eq_comm (a:=j+1),eq_comm (a:=d-w),quotient_digit hw,Nat.mul_succ]
    omega
  have h := Nat.mod_lt i hw
  omega

theorem outIndex_iff (z : Fin n × Fin c) (o : Fin (2*u)) :
    Short.Room.outIndex u w z = some o ↔ z.2.val+w*z.1.val=o.val := by
  unfold Short.Room.outIndex
  split
  · simp [Fin.ext_iff]
  · have := o.isLt;simp only [reduceCtorEq, false_iff];omega

def lookup2 (n c : ℕ) (X : Grid R) (i d : ℕ) := if i<n then pad c (X i) d else 0
def collapse (n c w : ℕ) (X : Grid R) (i : ℕ) :=
  lookup2 n c X (i/w) (i%w) +
    if 0 < i/w then lookup2 n c X (i/w-1) (i%w+w) else 0

theorem gather_one (X : Grid R) (i d : ℕ) :
    (∑ z : Fin n × Fin c, if z.1.val=i ∧ z.2.val=d then X z.1.val z.2.val else 0) =
      lookup2 n c X i d := by
  by_cases hi : i<n
  · by_cases hd : d<c
    · let p : Fin n × Fin c := (⟨i,hi⟩,⟨d,hd⟩)
      have he (z : Fin n × Fin c) : z.1.val=i ∧ z.2.val=d ↔ z=p := by
        simp [Prod.ext_iff,p,Fin.ext_iff]
      simp [he,lookup2,pad,hi,hd,p]
    have he (z : Fin n × Fin c) : z.2.val ≠ d := by have := z.2.isLt;omega
    simp [he,lookup2,pad,hi,hd]
  have he (z : Fin n × Fin c) : z.1.val ≠ i := by have := z.1.isLt;omega
  simp [he,lookup2,hi]

theorem collapse_output (hw : 0<w) (hc : c≤2*w) (X : Grid R) (o : Fin (2*u)) :
    collapse n c w X o.val =
      Short.Room.output u w (fun z : Fin n × Fin c => X z.1.val z.2.val) o := by
  have he (z : Fin n × Fin c) :=
    (outIndex_iff (w:=w) z o).trans (split_digit hw hc z.2.isLt)
  simp only [collapse,← gather_one,Short.Room.output,BSV2.gather,he,one_mul]
  by_cases hi : 0 < o.val/w
  · simp only [hi,ite_true,true_and]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    split_ifs <;> first | omega | simp
  · simp [hi]


end BSV2.Appendix.Product
