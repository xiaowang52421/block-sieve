import BSV2.AppendixProductCharges

/-! End-to-end time of the fixed polynomial product. The control
overhead includes even the unused trailing levels of the traversal. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}

def outside (Q U : ℕ) :=
  101 + 8*bits U + 46*(Q*U) + 2*(bits U)*(fee U+3) + shapeTime U
def coefficient (b : ℕ) := 1000+2^32*bill b

theorem time_eq (b l Q U : ℕ) :
    time b l Q U = outside Q U + ((∑ i ∈ range (bits U), debit b l Q U i)+
      schoolTime b (rows l Q U (bits U)) (size l U (bits U))) := by
  unfold time coreTime bottomTime travel startTime loadTime outside debit
  rw [sum_add_distrib]
  ring

theorem outside_le (hQ : 0<Q) (hU : 0<U) :
    outside Q U ≤ Q*(1000*U*(bits U)^32) := by
  let k := bits U
  have hk : 0<k := bits_pos U
  have h₁ : 1≤k^5 := Nat.one_le_pow _ _ hk
  have h₂ : k≤k^5 := Nat.le_self_pow (by decide) _
  have h₃ : k^3≤k^5 := Nat.pow_le_pow_right hk (by decide)
  have h₄ : k^4≤k^5 := Nat.pow_le_pow_right hk (by decide)
  have h₅ : outside Q U ≤ 950*k^5+46*(Q*U) := by
    unfold outside fee activeTime shapeTime
    unfold k at *
    nlinarith only [h₁,h₂,h₃,h₄]
  have h₆ : k^5 ≤ Q*U*k^32 := (Nat.pow_le_pow_right hk
    (by decide : 5≤32)).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hQ hU))
  have h₇ := Nat.le_mul_of_pos_right (Q*U) (Nat.pow_pos (n:=32) hk)
  apply h₅.trans
  rw [show Q*(1000*U*bits U^32)=1000*(Q*U*k^32) by unfold k;ring]
  omega

theorem Arena.recurrence (env : Arena b L B Q U l h) :
    time b l Q U ≤ outside Q U + Q*ShortCost.work l (bill b) env.small U := by
  rw [time_eq]
  exact Nat.add_le_add_left env.all_charges _

theorem Arena.quasilinear (env : Arena b L B Q U l h) :
    time b l Q U ≤ Q*(coefficient b*U*(bits U)^32) := by
  refine env.recurrence.trans ?_
  refine (Nat.add_le_add (outside_le env.rows env.order)
    (Nat.mul_le_mul_left _ (work_le env.small _ _))).trans_eq ?_
  unfold coefficient
  ring

theorem Arena.fast [NeZero b] [Nontrivial (V b L)] (env : Arena b L B Q U l h)
    (s : Mem) (ξ : ZMod b) (hz : ξ*(l:ZMod b)=1) (src : Sources B Q U h a d)
    (hx : Stored m a Q U X) (hy : Stored m d Q U Y) :
    ∃ v, Cmd.Runs m (regs s L Q U a d h) B (Q*(coefficient b*U*(bits U)^32)) v
        (product ξ l) ∧
      Keeps h (storage Q U) m v ∧ Stored v h Q (2*U) (convolve U X Y) := by
  obtain ⟨v,hv,hw⟩ := env.product_ok s ξ hz src hx hy
  exact ⟨v,hv.mono env.quasilinear,hw⟩


end BSV2.Appendix.Product.Machine
