import BSV2.AppendixProductMachine

/-! Uniform charge for the two forward transforms and the inverse
transform. Costs include dynamic parameter passing and all movement. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}

def bill (b : ℕ) := 1000*(passCost b+100)

theorem leaf_charge (b : ℕ) (hq : 0<q) (hu : 0<u) :
    schoolTime b q u ≤ q*(bill b*u^2) := by
  have h₁ : 1≤q*u := Nat.mul_pos hq hu
  have h₂ : q*u≤q*u^2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2≠0) _)
  unfold schoolTime bill passCost
  nlinarith only [h₁,h₂,Nat.zero_le (q*u^2*mixCost b)]

private theorem charge_arithmetic (b : ℕ) {D F Z : ℕ} (h₁ : 1≤D) (h₂ : k≤D)
    (h₃ : Z≤288*D) (h₄ : F≤D) :
    2*(33+8*k+(61+Z*(passCost b+80)))+
      (33+8*k+(69+(Z+F)*(passCost b+53))) ≤ D*bill b := by
  have h₅ := Nat.mul_le_mul_right (passCost b) h₃
  have h₆ := Nat.mul_le_mul_right (passCost b) h₄
  unfold bill
  nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆,Nat.zero_le (D*passCost b)]

theorem Arena.visit_charge (env : Arena b L B Q U l h) (hs : Slice Q U q u)
    (hb : 32<bits u) :
    forwardTime b l q u+backwardTime b l q u ≤ q*(bill b*u*bits u) := by
  have P := env.work hs hb (env.bounds.1.trans env.bounds.2.1)
  have h₁ := P.advance_le
  have h₂ := P.retreat_le
  have h₃ := Nat.mul_pos hs.rows hs.order
  have h₄ := Nat.le_mul_of_pos_right (q*u) (bits_pos u)
  have h₅ := (radixExp_le_bits env.small hb).trans (Nat.le_mul_of_pos_left _ h₃)
  have h₆ := Nat.mul_le_mul_left q (layer_le env.small hb)
  have h₇ := Nat.mul_pos h₃ (bits_pos u)
  unfold forwardTime backwardTime feedTime
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left h₁ _))
    (Nat.add_le_add_left h₂ _)).trans ?_
  rw [show q*(bill b*u*bits u)=q*u*bits u*bill b by ring]
  exact charge_arithmetic b h₇ h₅ (by nlinarith only [h₆]) h₄

def remaining (b l Q U : ℕ) (hl : l=2 ∨ l=3) (i : ℕ) :=
  rows l Q U i * ShortCost.work l (bill b) hl (size l U i)

def debit (b l Q U i : ℕ) :=
  charge (forwardTime b l) l Q U i + charge (backwardTime b l) l Q U i

namespace Arena
variable (env : Arena b L B Q U l h)
include env

theorem pay (i : ℕ) : debit b l Q U i+remaining b l Q U env.small (i+1) ≤
    remaining b l Q U env.small i := by
  have hs := env.layer i
  unfold debit charge remaining
  dsimp only
  by_cases hi : 32<bits (size l U i)
  · rw [ite_eq_left hi,ite_eq_left hi,size_large hi,rows_large Q hi,
      work_large env.small (bill b) hi,mul_add,← mul_assoc]
    rw [add_comm]
    exact Nat.add_le_add_left (env.visit_charge hs hi) _
  rw [ite_eq_right hi,ite_eq_right hi,size_small (le_of_not_gt hi),
    rows_small Q (le_of_not_gt hi),zero_add,zero_add]

theorem charges (i : ℕ) :
    (∑ j ∈ range i, debit b l Q U j)+remaining b l Q U env.small i ≤
      Q*ShortCost.work l (bill b) env.small U := by
  induction i with
  | zero => simp only [range_zero,sum_empty,zero_add,remaining,Product.rows,size,le_refl]
  | succ i ih =>
    rw [sum_range_succ,add_assoc]
    exact (Nat.add_le_add_left (env.pay i) _).trans ih

theorem all_charges :
    (∑ i ∈ range (bits U), debit b l Q U i)+
      schoolTime b (Product.rows l Q U (bits U)) (size l U (bits U)) ≤
      Q*ShortCost.work l (bill b) env.small U := by
  have hs := env.layer (bits U)
  have hh := env.charges (bits U)
  rw [remaining,work_small env.small (bill b) (terminal env.small U)] at hh
  exact (Nat.add_le_add_left (leaf_charge b hs.rows hs.order) _).trans hh

end Arena

end BSV2.Appendix.Product.Machine
