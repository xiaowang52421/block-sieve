import BSV2.AppendixProductButterfly

/-! Counted division by the fixed radix computes the residue stride.
Every transform starts with its input in the first sheet. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {A : ℕ}

def sheet (a N i : ℕ) := a+i*N
def fftRegs (s : Mem) (L q n c l k a : ℕ) := frame s [L,q*n,n,c,l,k,a]
def strideCode := Expr.fold (reg 0) (op .div (reg 3) (reg 5)) (op .div (reg 0) (reg 7))
def countCode := op .mul (reg 2) (reg 4)
def thisSheet := op .add (reg 7) (op .mul (reg 0) countCode)
def nextSheet := op .add thisSheet countCode
def stageArgs := [reg 1,reg 2,reg 3,reg 4,reg 5,strideCode,thisSheet,nextSheet]
def fft (b : ℕ) := Cmd.repeatN (reg 5) (.call stageArgs (pass b))

theorem sheet_next (a N i : ℕ) : sheet a N (i+1) = sheet a N i+N := by
  rw [sheet,sheet,Nat.succ_mul,add_assoc]

theorem sheet_mono (a N : ℕ) (h : i≤j) : sheet a N i≤sheet a N j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right N h) a

structure Layers (b L B q n c l k a : ℕ) : Prop where
  space : Space b L B
  rows : 0<q
  rank : 0<c
  narrow : c<n
  small : l=2 ∨ l=3
  power : n=l^k
  triple : 3*n≤B
  output : sheet a (q*n*c) (k+1)≤B

namespace Layers
variable (env : Layers b L B q n c l k a)
include env
theorem bound : 0<n ∧ l≤B ∧ k≤n ∧ n≤q*n ∧ q*n≤q*n*c ∧ q*n*c≤B := by
  have hc := env.rank
  have hn := env.narrow
  have hb := env.triple
  have hl := env.small
  have hM : q*n*c ≤ B := (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)).trans
    ((Nat.le_add_left ..).trans env.output)
  have hh := (Nat.lt_two_pow_self (n:=k)).le.trans (Nat.pow_le_pow_left
    (show 2≤l by omega) k)
  rw [← env.power] at hh
  exact ⟨by omega,by omega,hh,Nat.le_mul_of_pos_left _ env.rows,
    Nat.le_mul_of_pos_right _ hc,hM⟩

theorem stride (hi : i<k) : Stride n (n/l^(i+1)) l B := by
  refine ⟨⟨l^i,?_⟩,env.small,env.bound.1,env.triple⟩
  have hl : 0<l := by have := env.small;omega
  have hp : n=l^(k-(i+1))*l^(i+1) := by
    rw [← pow_add,Nat.sub_add_cancel hi,env.power]
  rw [hp,Nat.mul_div_cancel _ (Nat.pow_pos hl),pow_succ]

theorem strideCode_ok (m s : Mem) (hi : i<k) :
    Runs m (push (fftRegs s L q n c l k a) i) B (6+6*k) (n/l^(i+1)) strideCode := by
  let g := push (fftRegs s L q n c l k a) i
  obtain ⟨_,hb,hk,_,_,_⟩ := env.bound
  have hl : 0<l := by have := env.small;omega
  have h₃ := env.triple
  have hh := slot_ok m 0 (s:=g) (x:=i) rfl (show i≤B by omega)
  have hd := slot_ok m 3 (s:=g) (x:=n) rfl (show n≤B by omega)
  have he := slot_ok m 5 (s:=g) (x:=l) rfl hb
  let v (j : ℕ) := n/l^(j+1)
  have hv : v 0=n/l := by simp [v]
  have next (j : ℕ) (_ : j < i) :
      Runs m (push (push g j) (v j)) B 3 (v (j+1)) (op .div (reg 0) (reg 7)) := by
    let f := push (push g j) (v j)
    have h₀ := slot_ok m 0 (s:=f) (x:=v j) rfl
      (show v j≤B from (Nat.div_le_self ..).trans (by omega))
    have h₇ := slot_ok m 7 (s:=f) (x:=l) rfl hb
    have ha : v (j+1) = v j / l := by unfold v;rw [pow_succ,Nat.div_div_eq_div_mul]
    rw [ha]
    exact div_ok h₀ h₇ hl
  exact (fold_ok hh (div_ok hd he hl) (by omega) v hv next).mono (by omega)

end Layers

end BSV2.Appendix.Product.Machine
