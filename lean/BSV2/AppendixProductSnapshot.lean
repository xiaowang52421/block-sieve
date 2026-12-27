import BSV2.AppendixProductRadix

/-! Recomputing the shape at a requested level is polynomial in the
bit length of the original input. This work is charged per level,
never per active coefficient. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost

def sizeAt (l r : ℕ) (i : Expr) := Expr.fold i (reg r) (descendSize l)
def rowsAt (l p r : ℕ) (i : Expr) := Expr.fold i (reg p)
  (save (sizeAt l (r+2) (reg 1)) (descendRows l))

namespace Arena
variable (env : Arena b L B Q U l h)
include env

theorem descendRows_ok (m s : Mem) (i : ℕ) :
    Runs m (push (push s (Product.rows l Q U i)) (size l U i)) B
      (54*(bits U)^2) (Product.rows l Q U (i+1)) (descendRows l) := by
  let g := push s (Product.rows l Q U i)
  let f := push g (size l U i)
  have hs := env.layer i
  have h₀ := env.capacity hs
  have h₁ := (env.capacity (env.layer (i+1))).1
  have h₂ := env.arithmetic
  have h₃ := hs.size
  have he := small_ok (u:=size l U i) (s:=f) (i:=0) rfl m hs.order env.threshold h₀.2.1
  have hv : 1≤(bits U)^2 := Nat.one_le_pow _ _ (bits_pos U)
  have hd := slot_ok m 1 (s:=f) rfl h₀.1
  by_cases ha : bits (size l U i)≤32
  · rw [ite_eq_left ha] at he
    rw [rows_small Q ha]
    exact (yes_ok he one_ne_zero hd _).mono (by omega)
  rw [ite_eq_right ha] at he
  rw [rows_large Q (lt_of_not_ge ha)] at h₁ ⊢
  have hm := Nat.pow_le_pow_left (bits_mono h₃) 2
  have hc := baseE_ok (B:=B) m g env.small (lt_of_not_ge ha) (by omega)
  exact (no_ok he _ (mul_ok hd hc h₁)).mono (by omega)

theorem sizeAt_ok (hr : s r=U) (he : Runs m s B t i e) (hi : i≤bits U) :
    Runs m s B (t+62*(bits U)^3) (size l U i) (sizeAt l r e) := by
  have h₁ := env.arithmetic
  have hv := slot_ok m r hr (show U≤B by omega)
  have hf := fold_ok he hv (result_le he) (size l U) rfl
    (fun j _ => Machine.descendSize_ok m (push s j) env.small env.order env.threshold h₁ j)
  have hp := Nat.one_le_pow 2 (bits U) (bits_pos U)
  have hx := Nat.mul_le_mul hi (show 56*(bits U)^2+3≤59*(bits U)^2 by omega)
  have hy : 1≤(bits U)^3 := Nat.one_le_pow _ _ (bits_pos U)
  exact hf.mono (by nlinarith only [hx,hy])

theorem rowsAt_ok (hp : s p=Q) (hr : s r=U) (he : Runs m s B t i e) (hi : i≤bits U) :
    Runs m s B (t+124*(bits U)^4) (Product.rows l Q U i) (rowsAt l p r e) := by
  have h₁ := (env.capacity env.start).1
  have h₂ := env.arithmetic
  have h₃ := bits_le env.order
  have hv := slot_ok m p hp h₁
  have step (j : ℕ) (hj : j < i) :
      Runs m (push (push s j) (Product.rows l Q U j)) B
        (2+62*(bits U)^3+54*(bits U)^2) (Product.rows l Q U (j+1))
        (save (sizeAt l (r+2) (reg 1)) (descendRows l)) := by
    let g := push (push s j) (Product.rows l Q U j)
    have h := slot_ok m 1 (s:=g) (x:=j) rfl (show j≤B by omega)
    have hx := env.sizeAt_ok (r:=r+2) (s:=g) hr h (hj.le.trans hi)
    exact (save_ok hx (env.descendRows_ok m (push s j) j)).mono (by omega)
  have hf := fold_ok he hv (result_le he) (Product.rows l Q U) rfl step
  have hs : 1≤(bits U)^3 := Nat.one_le_pow _ _ (bits_pos U)
  have ht : (bits U)^2≤(bits U)^3 := Nat.pow_le_pow_right (bits_pos U) (by decide)
  have hx := Nat.mul_le_mul hi (show 2+62*(bits U)^3+54*(bits U)^2+3≤121*(bits U)^3 by omega)
  have hy : 1≤(bits U)^4 := Nat.one_le_pow _ _ (bits_pos U)
  exact hf.mono (by nlinarith only [hx,hy])

end Arena

end BSV2.Appendix.Product.Machine
