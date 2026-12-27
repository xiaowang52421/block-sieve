import BSV2.AppendixGridDesign
import BSV2.AppendixGridAmortized

/-! Selection and ledger generation are charged per layer. The amount
includes both bitmaps, all intermediate arithmetic and all temporary
storage. A fixed extra power of the height can be paid as well. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
variable {T : Pairs I} {J : Finset (Fin G)} {l : ℕ}
namespace Score
open Cost Supply Filter
variable {S p : ℕ}

theorem design_exact (N G : ℕ) :
    designTime N G = 536+302*N+30*G+348*N*G := by
  unfold designTime selectTime gateTime hitTime prepareTime
  ring

theorem design_size (h : Bank.Large n S) (hH : 51000 ≤ H n)
    (hG : G ≤ 2*H n) (hN : N ≤ Bank.limit (ell n) S) :
    designTime N G + designSize N G + ceiling (ell n) G ≤
      Bank.limit (ell n) S*H n^3 := by
  let U := Bank.limit (ell n) S
  have h₁ : 1 ≤ U := h.limit_pos
  have h₂ : N ≤ U := hN
  have h₃ : U ≤ U*H n := Nat.le_mul_of_pos_right _ (by omega)
  have h₄ : N*G ≤ U*(2*H n) := Nat.mul_le_mul h₂ hG
  have h₅ : H n ≤ U*H n := Nat.le_mul_of_pos_left _ h₁
  have h₆ : U*H n ≤ U*H n^2 := by rw [sq,← mul_assoc]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h₇ : H n^2 ≤ U*H n^2 := Nat.le_mul_of_pos_left _ h₁
  have hu : ell n ≤ H n := h.high
  have h₈ : ceiling (ell n) G ≤ 49152*H n^2 := by
    calc
      _ ≤ 4096*(3*H n)*(4*H n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = _ := by ring
  have h₉ := Nat.mul_le_mul_left (U*H n^2) hH
  change _ ≤ U*H n^3
  rw [design_exact]
  unfold designSize reserved
  nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hG]

theorem design_cheap (r : ℕ) :
    ∀ᶠ n in atTop, ∀ S, Resolution n S → ∀ G ≤ 2*H n,
      ∀ N ≤ Bank.limit (ell n) S,
        (designTime N G + designSize N G + ceiling (ell n) G) * H n^r ≤ S := by
  filter_upwards [Bank.large_eventually,H_to_top.eventually (eventually_ge_atTop 51000),
    ell_to_top.eventually (eventually_ge_atTop (3+r))] with n hn hH he
  intro S hs G hG N hN
  exact Bank.absorb (design_size (hn S hs) hH hG hN) he

theorem design_fits (h : Bank.Large n S) (hd :
    (designTime N G + designSize N G + ceiling (ell n) G) * H n^r ≤ S)
    (hg : g ≤ (n+2)^p) :
    g + designSize N G + ceiling (ell n) G ≤ 2^wordBits n (p+2)-1 := by
  have h₁ := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (H_pos n))).trans hd
  have h₂ := Bank.add_room hg (h₁.trans h.S_le)
  have h₃ : g+designSize N G+ceiling (ell n) G ≤ (n+2)^(p+2) := by omega
  exact Nat.le_sub_one_of_lt (h₃.trans_lt (word_fits n (by omega : 0 < p+2)))

end Score
end BSV2.Appendix.Gen.Emit.Grid
