import BSV2.RAMDFTResult

/-! Recursion is on a fixed depth D in the finite syntax. A job is
represented by eight natural-number registers. The word modulus is
2^X+1 for X=2^h and the input length is K=2^k with k ≤ D*h. -/
namespace BSV2.RAM.Short
open Expr BSV2.Dyadic DFT

structure Job where
  X : ℕ
  h : ℕ
  k : ℕ
  K : ℕ
  a : ℕ
  b : ℕ
  u : ℕ
  w : ℕ

def space (D h K : ℕ) := 8*D*(h+2)*K

def factor : ℕ → ℕ
  | 0 => 100
  | D+1 => 2000+2*factor D

def duration (D h K : ℕ) := factor D*(h+2)*K

namespace Job
variable (J : Job)

def regs (s : Mem) := frame s [J.X,J.h,J.k,J.K,J.a,J.b,J.u,J.w]
def q := min J.h J.k
def j := J.q+1
def Q := 2^J.q
def N := 2*J.Q
def T := 2*J.K
def e := J.k-J.q
def L := 2^J.e

def slab := fftSpan J.j J.T
def p := J.w+J.slab
def r := J.p+J.slab
def l₁ := J.w+J.j*J.T
def l₂ := J.p+J.j*J.T
def last := J.r+fftSpan J.j (2*J.T)

def innerRegs (s : Mem) := frame (J.regs s) [J.j,J.N,J.L,J.e,J.T,modulus J.X]
def outerRegs (s : Mem) := frame (J.innerRegs s) [J.p,J.r,J.l₁,J.l₂,J.last]
def child (z : ℕ) : Job :=
  ⟨J.X,J.h,J.e,J.L,J.l₁+z*J.L,J.l₂+z*J.L,J.r+z*(2*J.L),J.last⟩

theorem order : J.N = 2^J.j := (pow_succ' 2 J.q).symm
theorem block : 0 < J.L := by unfold L; positivity
theorem groups : 0 < J.N := by rw [J.order]; positivity
theorem split (he : J.K = 2^J.k) : J.K = J.Q*J.L := by
  rw [he,Q,L,← pow_add,e,q,Nat.add_sub_of_le (min_le_right _ _)]

theorem doubled (he : J.K = 2^J.k) : J.T = J.N*J.L := by
  rw [T,N,Nat.mul_assoc,← J.split he]

theorem buffer : J.l₁+J.T=J.p ∧ J.l₂+J.T=J.r ∧
    J.last=J.w+4*J.slab ∧ J.r+2*J.T ≤ J.last := by
  unfold last l₂ r l₁ p slab fftSpan
  simp only [show J.j*(2*J.T)=2*(J.j*J.T) by ring]
  omega

end Job

structure Valid (J : Job) (D P B : ℕ) : Prop extends Fit J.X B where
  bits : J.X = 2^J.h
  length : J.K = 2^J.k
  depth : J.k ≤ D*J.h
  left : J.a+J.K ≤ J.u
  right : J.b+J.K ≤ J.u
  output : J.u+J.T ≤ J.w
  work : J.w+space D J.h J.K ≤ P
  bound : P ≤ B

namespace Valid
variable {J : Job} {D P B : ℕ}

theorem positive (h : Valid J D P B) : 0 < J.K := by rw [h.length]; positivity

theorem entries (h : Valid J D P B) :
    J.X ≤ B ∧ J.h ≤ B ∧ J.k ≤ B ∧ J.K ≤ B ∧ J.a ≤ B ∧ J.b ≤ B ∧ J.u ≤ B ∧ J.w ≤ B ∧
    J.T ≤ B := by
  have hx := h.period
  have ht := h.left
  have hb := h.right
  have hu := h.output
  have hw := h.work.trans h.bound
  have hh := (Nat.lt_two_pow_self (n:=J.h)).trans_eq h.bits.symm
  have hk := (Nat.lt_two_pow_self (n:=J.k)).trans_eq h.length.symm
  omega

theorem divides (h : Valid J D P B) : J.N ∣ 2*J.X := by
  rw [Job.N,Job.Q,h.bits]
  exact Nat.mul_dvd_mul_left 2 (pow_dvd_pow _ (min_le_left _ _))

theorem outer (h : Valid J D P B) :
    J.j ≤ B ∧ J.N ≤ B ∧ J.L ≤ B ∧ J.e ≤ B := by
  have hn := (Nat.le_of_dvd (Nat.mul_pos (by decide : 0<2) h.pos) h.divides).trans h.period
  have hj := (Nat.lt_two_pow_self (n:=J.j)).trans_eq J.order.symm
  have le := Nat.le_mul_of_pos_left J.L J.groups
  rw [← J.doubled h.length] at le
  have he : J.e < J.L := Nat.lt_two_pow_self
  obtain ⟨_,_,_,_,_,_,_,_,ht⟩ := h.entries
  omega

end Valid
end BSV2.RAM.Short
