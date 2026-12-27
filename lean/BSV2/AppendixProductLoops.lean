import BSV2.AppendixProductIteration

/-! The two counted traversal loops have opposite index orders. The
cost is the sum over the levels actually active, plus the explicitly
paid control and shape overhead for all iterations. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}

def reverseKey := op .sub (op .sub (reg 8) (lit 1)) (reg 0)
def forwardLoop (ξ : ZMod b) (l : ℕ) := Cmd.repeatN (reg 7) (visit l (reg 0) (twoCalls ξ l))
def backwardLoop (ξ : ZMod b) (l : ℕ) := Cmd.repeatN (reg 7) (visit l reverseKey (oneCall ξ l))
def travel (F : ℕ → ℕ → ℕ) (l Q U : ℕ) :=
  3+bits U*(fee U+3)+∑ i ∈ range (bits U), charge F l Q U i

theorem travel_eq (F : ℕ → ℕ → ℕ) (l Q U : ℕ) :
    1+(2+∑ i ∈ range (bits U), (fee U+charge F l Q U i+3))=travel F l Q U := by
  simp only [travel,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  ring

namespace Arena
variable (env : Arena b L B Q U l h)
include env

theorem forwardLoop_ok [NeZero b] (s : Mem) (ξ : ZMod b) (hx : Inputs m h Q U Q U X Y) :
    ∃ v, Cmd.Runs m (coreRegs s L Q U h) B (travel (forwardTime b l) l Q U) v
        (forwardLoop ξ l) ∧
      Keeps h (storage Q U) m v ∧ atInput v h l Q U (bits U) X Y := by
  let g := coreRegs s L Q U h
  let P := fun i v => Keeps h (storage Q U) m v ∧ atInput v h l Q U i X Y
  let T := fun i => fee U+charge (forwardTime b l) l Q U i
  have hh := (bits_le env.order).trans (env.capacity env.start).2.1
  have init : P 0 m := ⟨Keeps.refl _ _ _,hx⟩
  have step (i : ℕ) (hi : i<bits U) (v : Mem) (hv : P i v) :
      ∃ z, Cmd.Runs v (push g i) B (T i) z (visit l (reg 0) (twoCalls ξ l)) ∧
        P (i+1) z := by
    have he := slot_ok v 0 (s:=push g i) (x:=i) rfl (hi.le.trans hh)
    obtain ⟨z,hz,hk,hy⟩ := env.forwardVisit s ξ (he.mono (by decide : 1≤7)) hi.le hv.2
    exact ⟨z,hz,hv.1.trans hk,hy⟩
  have ht := slot_ok m 7 (s:=g) (x:=bits U) rfl hh
  rw [← travel_eq]
  exact Cmd.repeat_inv ht P T init step

theorem backwardLoop_ok [NeZero b] [Nontrivial (V b L)]
    (s : Mem) (ξ : ZMod b) (hz : ξ*(l:ZMod b)=1)
    (hx : atOutput m h l Q U (bits U) X Y) :
    ∃ v, Cmd.Runs m (coreRegs s L Q U h) B (travel (backwardTime b l) l Q U) v
        (backwardLoop ξ l) ∧
      Keeps h (storage Q U) m v ∧ Stored v h Q (2*U) (convolve U X Y) := by
  let g := coreRegs s L Q U h
  let P := fun i v => Keeps h (storage Q U) m v ∧ atOutput v h l Q U (bits U-i) X Y
  let T := fun i => fee U+charge (backwardTime b l) l Q U (bits U-1-i)
  have hh := (bits_le env.order).trans (env.capacity env.start).2.1
  have init : P 0 m := ⟨Keeps.refl _ _ _,hx⟩
  have step (i : ℕ) (hi : i<bits U) (v : Mem) (hv : P i v) :
      ∃ z, Cmd.Runs v (push g i) B (T i) z (visit l reverseKey (oneCall ξ l)) ∧
        P (i+1) z := by
    let f := push g i
    have he := slot_ok v 0 (s:=f) (x:=i) rfl (hi.le.trans hh)
    have ht := slot_ok v 8 (s:=f) (x:=bits U) rfl hh
    have hd := sub_ok (sub_ok ht (lit_ok v f (show 1≤B by omega))) he
    obtain ⟨hk,hw⟩ := hv
    rw [show bits U-i=bits U-1-i+1 by omega] at hw
    obtain ⟨z,hz',hk',hy⟩ := env.backwardVisit s ξ hz hd (by omega) hw
    refine ⟨z,hz',hk.trans hk',?_⟩
    rw [show bits U-(i+1)=bits U-1-i by omega]
    exact hy
  have ht := slot_ok m 7 (s:=g) (x:=bits U) rfl hh
  obtain ⟨v,hv,hk,hy⟩ := Cmd.repeat_inv ht P T init step
  rw [Nat.sub_self] at hy
  rw [← travel_eq,← sum_range_reflect (fun i => fee U+charge (backwardTime b l) l Q U i+3)]
  exact ⟨v,hv,hk,hy⟩

end Arena

end BSV2.Appendix.Product.Machine
