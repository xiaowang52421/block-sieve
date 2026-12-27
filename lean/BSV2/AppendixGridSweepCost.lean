import BSV2.AppendixGridSweepRun
import BSV2.SparseCountScan

/-! Direct alignment with SparseCount.scan. For positive rank and
nonempty input, all fixed calls and both layout conversions are paid
by the full first phase, even when there are no hits. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
variable {z : Address I → V b L} {p : Bool} {y₀ : ℕ}
variable {P : Bank.Plan b} {R : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {X : Coding.Cell I e → V b L} {A : PowerVec (ZMod b) E e}
variable {J : Finset (Fin G)} {S : Finset (Address I)}
namespace Sweep
open Moves
variable {o₁ o₂ : ℕ} {f : ℕ}
variable {hs : eligible S Jᶜ}
variable {A₀ l q : ℕ} {α : ℝ}

theorem first_extra (hp : Bank.Paid P A₀ α) (ha : 0 ≤ α)
    (hc : A₀+135+r ≤ l^q) (C : Radix.Letters I) (Q : Pairs I)
    (e : ℕ) (hs' : eligible S J) (ht : t+8 ≤ r*e*S.card) :
    t+charge P (Layout.restrictTo C Q hs') e ≤ denseCap e l q α S.card J.card := by
  have hp' := partial_bound hp ha C Q e hs'
  have h₁ := Real.one_le_rpow (by simp : (1:ℝ) ≤ (J.card:ℝ)+1) ha
  have h₂ : (t:ℝ)+8 ≤ (r:ℝ)*e*S.card := by exact_mod_cast ht
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (r:ℝ)*e*S.card)
  have h₄ : ((A₀+135+r:ℕ):ℝ) ≤ (l:ℝ)^q := by exact_mod_cast hc
  unfold denseCap
  apply Nat.le_floor
  rw [Nat.cast_add]
  apply le_trans _ (show ((A₀+135+r:ℕ):ℝ)*e*S.card*((J.card:ℝ)+1)^α ≤ _ by gcongr)
  push_cast at hp' ⊢
  linarith

theorem bound (hp : Bank.Paid P A₀ α) (ha : 0 ≤ α)
    (hc : A₀+135+145 ≤ l^q) (he : 0 < e) (hN : 0 < total I)
    (C : Radix.Letters I) (Q : Pairs I) (hs : eligible S Jᶜ) :
    time P C Q hs e ≤ denseCap e l q α (total I) J.card+
      denseCap e l q α S.card (Jᶜ).card := by
  let t := 86+22*e*S.card+29*e*total I
  have hn := Nat.mul_pos he hN
  have hv := Nat.mul_le_mul_left e (show S.card ≤ total I from card_le_univ _)
  have ht : t+8 ≤ 145*e*(univ : Finset (Address I)).card := by
    rw [card_univ]
    change t+8 ≤ 145*e*total I
    unfold t
    nlinarith only [hn,hv]
  have h₁ : t+charge P (front C Q J) e ≤ denseCap e l q α (total I) J.card := by
    have h := first_extra hp ha hc C Q e (eligible_all J) ht
    rw [card_univ] at h
    exact h
  have h₂ : charge P (rear C Q hs) e ≤ 8+denseCap e l q α S.card (Jᶜ).card :=
    partial_cap hp ha (by omega : A₀+135 ≤ l^q) C Q e hs
  unfold time
  unfold t at h₁
  omega

theorem scan_bound (hp : Bank.Paid P A₀ α) (ha : 0 ≤ α)
    (hc : A₀+135+145 ≤ l^q) (he : 0 < e) (hN : 0 < total I)
    (C : Radix.Letters I) (Q : Pairs I) (w : ∀ i, I i → ℤ)
    (hd : 0 < d) (hj : j < G/d) :
    time P C Q (eligible_hits w (chunk G d j) l) e ≤
      SparseCount.scan (denseCap e l q α) w l d j := by
  have h := bound hp ha hc he hN C Q (eligible_hits w (chunk G d j) l)
  rw [card_compl,Fintype.card_fin,chunk_card hd hj] at h
  exact h

end Sweep
end BSV2.Appendix.Gen.Emit.Grid
