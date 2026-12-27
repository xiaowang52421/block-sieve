import BSV2.AppendixProductShift

/-! For either radix a reduction modulo its ordinary relation is
one subtraction per retained coefficient. -/
namespace BSV2.Appendix.Product
open Finset
variable {u n c k l t d i m w q r : ℕ}
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]

def project (n c : ℕ) (x : ℕ → R) (i : ℕ) := x i - x (c+i%(n-c))
def twiddle (n c d : ℕ) (x : ℕ → R) := project n c (rotate n c d x)
def reduce (n c : ℕ) (x : ℕ → R) := project n c (foldPair n c x)

theorem poly_project {z : E} (hl : l=2 ∨ l=3) (hn : n=c+t) (hc : c=(l-1)*t)
    (hz : Short.law l t z) (x : ℕ → R) :
    poly z c (project n c x) = poly z n x := by
  rw [hn]
  simp only [project,poly,Nat.add_sub_cancel_left,map_sub,sub_mul,sum_sub_distrib,
    sum_range_add]
  rw [sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  rcases hl with rfl|rfl
  · simp only [Short.law,ite_true] at hz
    have h : z^t = -1 := eq_neg_of_add_eq_zero_left hz
    simp only [Nat.reduceSub,one_mul] at hc
    rw [hc]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.mod_eq_of_lt (mem_range.mp hi),pow_add,h]
    ring
  · simp only [Short.law,show ¬ (3:ℕ)=2 by decide,ite_false] at hz
    have h : z^(2*t) = -(z^t+1) := eq_neg_of_add_eq_zero_left hz
    simp only [Nat.reduceSub] at hc
    rw [hc,show 2*t=t+t by omega,sum_range_add,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.add_mod_left,Nat.mod_eq_of_lt (mem_range.mp hi),
      pow_add z (t+t),← two_mul,h,pow_add]
    ring

structure Auxiliary (l n c : ℕ) (B : PowerVec R E c) : Prop where
  small : l=2 ∨ l=3
  length : c=(l-1)*(n-c)
  fits : c≤n
  root : B.T^n=1
  law : Short.law l (n-c) B.T

namespace Auxiliary
variable {B : PowerVec R E c} (h : Auxiliary l n c B)
include h

theorem project_eq (x : ℕ → R) :
    B.decode (takeAt c (project n c x)) = poly B.T n x :=
  (poly_decode B _).symm.trans (poly_project h.small (Nat.add_sub_of_le h.fits).symm
    h.length h.law _)

theorem twiddle_eq (d : ℕ) (x : ℕ → R) :
    B.decode (takeAt c (twiddle n c d x)) = B.T^d * B.decode (takeAt c x) := by
  rw [twiddle,h.project_eq,poly_rotate h.root h.fits,poly_decode]

theorem reduce_eq (x : ℕ → R) :
    B.decode (takeAt c (reduce n c x)) = poly B.T (2*c) x := by
  rw [reduce,h.project_eq,poly_foldPair h.root h.fits]

end Auxiliary

end BSV2.Appendix.Product
