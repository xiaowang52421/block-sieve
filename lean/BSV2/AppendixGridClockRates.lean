import BSV2.AppendixGridClockRun

/-! Cost of both matching compilers, both bitmaps, ledger and one
empty-batch call, including reserved space and score arithmetic.
The source row tables are explicit inputs, not generated constants. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G n r i j k b B t a u N F h c : ℕ} {m s w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Sync.Match (I i)}
variable [∀ i, DecidableEq (I i)]
variable {T : ∀ i, Sync.Match (I i)} {a' : ℕ}
variable {d l : ℕ} {J : Finset (Fin G)}
variable {P : Bank.Plan b} {e L z R : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {X : Coding.Cell I e → V b L}
open Cost Supply Filter
variable {S p₀ : ℕ}

theorem time_exact (N G F : ℕ) :
    buildTime N G F = 658+302*N+210*G+144*G*F+348*N*G := by
  unfold buildTime duplexTime bookTime
  rw [Score.design_exact]
  ring

def setup (N G F l : ℕ) := buildTime N G F+66+buildSize N G F+Score.ceiling l G

theorem setup_size (h : Bank.Large n S) (hH : 52000 ≤ H n)
    (hG : G ≤ 2*H n) (hN : N ≤ Bank.limit (ell n) S) (hF : F ≤ Bank.limit (ell n) S) :
    setup N G F (ell n) ≤ Bank.limit (ell n) S*H n^3 := by
  let U := Bank.limit (ell n) S
  have h₀ : 1 ≤ U := h.limit_pos
  have h₁ : N ≤ U := hN
  have h₂ : F ≤ U := hF
  have h₃ : U ≤ U*H n := Nat.le_mul_of_pos_right _ (by omega)
  have h₄ : N*G ≤ U*(2*H n) := Nat.mul_le_mul h₁ hG
  have h₅ : F*G ≤ U*(2*H n) := Nat.mul_le_mul h₂ hG
  have h₆ : H n ≤ U*H n := Nat.le_mul_of_pos_left _ h₀
  have h₇ : U*H n ≤ U*H n^2 := by rw [sq,← mul_assoc];exact Nat.le_mul_of_pos_right _ (by omega)
  have h₈ : H n^2 ≤ U*H n^2 := Nat.le_mul_of_pos_left _ h₀
  have hu : ell n ≤ H n := h.high
  have h₉ : Score.ceiling (ell n) G ≤ 49152*H n^2 := by
    calc
      _ ≤ 4096*(3*H n)*(4*H n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = _ := by ring
  have hp := Nat.mul_le_mul_left (U*H n^2) hH
  change _ ≤ U*H n^3
  unfold setup buildSize extent Score.designSize reserved
  rw [time_exact]
  nlinarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hp,hG]

theorem cheap (r : ℕ) :
    ∀ᶠ n in atTop, ∀ S, Resolution n S → ∀ G ≤ 2*H n,
      ∀ N ≤ Bank.limit (ell n) S, ∀ F ≤ Bank.limit (ell n) S,
        setup N G F (ell n)*H n^r ≤ S := by
  filter_upwards [Bank.large_eventually,H_to_top.eventually (eventually_ge_atTop 52000),
    ell_to_top.eventually (eventually_ge_atTop (3+r))] with n hn hH he
  intro S hs G hG N hN F hF
  exact Bank.absorb (setup_size (hn S hs) hH hG hN hF) he

theorem word_fit (h₀ : Bank.Large n S) (hd : setup N G F (ell n)*H n^r ≤ S)
    (hg : h ≤ (n+2)^p₀) :
    h+buildSize N G F+Score.ceiling (ell n) G ≤ 2^wordBits n (p₀+2)-1 := by
  have h₁ := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (H_pos n))).trans hd
  have h₂ := Bank.add_room hg (h₁.trans h₀.S_le)
  unfold setup at h₂
  have h₃ : h+buildSize N G F+Score.ceiling (ell n) G ≤ (n+2)^(p₀+2) := by omega
  exact Nat.le_sub_one_of_lt (h₃.trans_lt (word_fits n (by omega : 0 < p₀+2)))

theorem run_bound {A₀ : ℕ} {α : ℝ}
    (hpay : Bank.Paid P A₀ α) (ha : 0 ≤ α) (hl : A₀+135 ≤ l^2)
    (C : Radix.Letters I) (T M : ∀ i, Sync.Match (I i)) (J : Finset (Fin G)) (e F : ℕ) :
    runTime P (layout C T M J l) e F ≤ buildTime (total I) G F+66+
      denseCap e l 2 α (hits (Score.signs (Clock.pairs T)) J l).card (Jᶜ).card := by
  have h₀ : charge P (layout C T M J l) e ≤ 8+
      denseCap e l 2 α (hits (Score.signs (Clock.pairs T)) J l).card (Jᶜ).card :=
    partial_cap hpay ha hl C (Clock.pairs M) e (eligible_hits _ _ _)
  unfold runTime
  omega

end BSV2.Appendix.Gen.Emit.Grid.Clock
