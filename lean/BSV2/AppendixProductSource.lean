import BSV2.AppendixProductSchool

/-! Verification of every intermediate integer in the address of a
Stockham summand. No digit reversal table is read or assumed. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {A r₀ α α' g₀ : ℕ}
variable {en ec ei ej eA el ea ep : Expr}
variable {tn tc ti tj tA tl ta tp : ℕ}

def freqE (n A i : Expr) := op .div (op .mod i n) A
def residueE (n A i : Expr) := op .mod (op .mod i n) A
def angleE (n A i j : Expr) := op .mul A (op .mul (freqE n A i) j)
def priorE (n A l i j : Expr) :=
  op .add (op .add (op .mul (op .div i n) n)
    (op .mul (op .mod (freqE n A i) (op .div n (op .mul A l))) (op .mul A l)))
    (op .add (residueE n A i) (op .mul A j))

structure Stride (n A l B : ℕ) : Prop where
  split : ∃ k, n=A*(k*l)
  small : l=2 ∨ l=3
  positive : 0<n
  room : 3*n≤B

namespace Stride
variable (env : Stride n A l B)
include env

theorem capacity : 0<A ∧ 0<l ∧ A*l≤n ∧ 0<n/(A*l) := by
  obtain ⟨k,hk⟩ := env.split
  obtain ⟨hA,hr⟩ := split_pos hk env.positive
  obtain ⟨hp,hl⟩ := split_pos rfl hr
  have hn : n=k*(A*l) := by rw [hk];ring
  exact ⟨hA,hl,(Nat.le_mul_of_pos_left _ hp).trans_eq hn.symm,by
    rw [hn,Nat.mul_div_cancel _ (Nat.mul_pos hA hl)];exact hp⟩

theorem angle_ok (hn : Runs m s B tn n en) (ha : Runs m s B tA A eA)
    (hi : Runs m s B ti i ei) (hj : Runs m s B tj j ej) (hl : j<l) :
    Runs m s B (tn+2*tA+ti+tj+4) (angle n A i j) (angleE en eA ei ej) := by
  have hx : angle n A i j ≤ B :=
    (angle_lt A env.positive i hl).le.trans (by have := env.room;rcases env.small with rfl|rfl <;> omega)
  have hA := env.capacity.1
  have h₀ := div_ok (mod_ok hi hn env.positive) ha hA
  have h₁ : freq n A i*j ≤ B := (Nat.le_mul_of_pos_left _ hA).trans hx
  exact (mul_ok ha (mul_ok h₀ hj h₁) hx).mono (by omega)

theorem prior_ok (hn : Runs m s B tn n en) (ha : Runs m s B tA A eA)
    (hl : Runs m s B tl l el) (hi : Runs m s B ti i ei) (hj : Runs m s B tj j ej)
    (hi' : i<q*n) (hj' : j<l) (hb : q*n≤B) :
    Runs m s B (5*tn+5*tA+2*tl+3*ti+tj+16) (prior n A l i j) (priorE en eA el ei ej) := by
  obtain ⟨hA,hL,h₀,h₁⟩ := env.capacity
  obtain ⟨k,hk⟩ := env.split
  have hx := (prior_lt hk env.positive hi' hj').le.trans hb
  have h₂ := mul_ok ha hl (h₀.trans (result_le hn))
  have h₃ := div_ok hn h₂ (Nat.mul_pos hA hL)
  have h₄ := mod_ok hi hn env.positive
  have h₅ := mod_ok (div_ok h₄ ha hA) h₃ h₁
  have h₆ := mod_ok h₄ ha hA
  unfold prior slot freq residue at hx
  have h₇ := mul_ok (div_ok hi hn env.positive) hn (by omega)
  have h₈ := add_ok h₇ (mul_ok h₅ h₂ (by omega)) (by omega)
  have h₉ := add_ok h₆ (mul_ok ha hj (by omega)) (by omega)
  exact (add_ok h₈ h₉ hx).mono (by omega)

end Stride

end BSV2.Appendix.Product.Machine
