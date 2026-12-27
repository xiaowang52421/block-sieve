import BSV2.AppendixProductSlot

/-! Iterative Fourier transform with a single address formula for
every row. Its correctness uses dft_product on strided subsequences. -/
namespace BSV2.Appendix.Product
open Finset
variable {u n c k l t d i m w q r : ℕ}
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {p j a A : ℕ}

def stage (n c l A : ℕ) (X : Grid R) (i d : ℕ) :=
  ∑ j ∈ range l, twiddle n c (angle n A i j) (X (prior n A l i j)) d

def waves (n c l : ℕ) (X : Grid R) : ℕ → Grid R
  | 0 => X
  | j+1 => stage n c l (n/l^(j+1)) (waves n c l X j)

def value (B : PowerVec R E c) (X : Grid R) (i : ℕ) := B.decode (takeAt c (X i))

namespace Auxiliary
variable {B : PowerVec R E c} (h : Auxiliary l n c B)
include h

theorem stage_eq (X : Grid R) (i A : ℕ) :
    value B (stage n c l A X) i =
      ∑ j : Fin l, B.T^(angle n A i j.val)*value B X (prior n A l i j.val) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => B.T^(angle n A i j)*value B X (prior n A l i j)) l]
  simp only [value,← h.twiddle_eq]
  simp only [PowerVec.decode,takeAt,stage,map_sum,sum_mul]
  rw [sum_comm]

theorem waves_eq (X : Grid R) (p k : ℕ) (hm : m=l^k) (hn : n=A*m)
    (ha : a<A) (i : Fin m) :
    value B (waves n c l X k) (slot n A p i.val a) =
      dft m (B.T^A) (fun j => value B X (slot n A p j.val a)) i := by
  have hl : 0<l := by have := h.small;omega
  induction k generalizing A a m with
  | zero =>
    rw [pow_zero] at hm
    subst m
    rw [dft_single,waves]
  | succ k ih =>
    rw [pow_succ] at hm
    subst m
    have hm := Nat.pow_pos (n:=k) hl
    have hn' : n=(A*l)*l^k := by rw [hn];ring
    have hn'' : n=A*(l^k*l) := hn
    have hq : n/l^(k+1) = A := by rw [pow_succ,hn,Nat.mul_div_cancel _ (Nat.mul_pos hm hl)]
    rw [waves,hq,h.stage_eq]
    rw [dft_product (l:=l) hm (B.T^A) (by rw [← pow_mul,← hn''];exact h.root)]
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨hp,he⟩ := source_slot (j:=j.val) p hn'' i.isLt ha
    rw [hp,he,pow_mul B.T A,show i.val%l^k=(remIndex hm i).val from rfl,
      ih rfl hn' (residue_lt ha j.isLt) (remIndex hm i)]
    congr 2
    · exact pow_mul B.T A l
    funext z
    change value B X (slot n (A*l) p z.val (a+A*j.val)) =
      value B X (slot n A p (j.val+l*z.val) a)
    congr 1
    unfold slot
    ring

theorem dft_eq (X : Grid R) (p : ℕ) (hn : n=l^k) (i : Fin n) :
    value B (waves n c l X k) (p*n+i.val) =
      dft n B.T (fun j => value B X (p*n+j.val)) i := by
  have he := h.waves_eq X p k (A:=1) (a:=0) hn (one_mul _).symm (by decide) i
  simpa only [slot,mul_one,add_zero,pow_one] using he

end Auxiliary

end BSV2.Appendix.Product
