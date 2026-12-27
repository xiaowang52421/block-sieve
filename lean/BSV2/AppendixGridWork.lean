import BSV2.AppendixGridActive

/-!
Exact comparison with the existing SparseCount charges. The only
term for visiting addresses is proportional to e times the selected
volume. The in-place call wrapper has an explicit constant charge
even when the volume or coordinate rank is zero.
-/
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
variable {J : Finset (Fin G)} {S : Finset (Address I)} {C₀ l q : ℕ} {α : ℝ}

def work (P : Bank.Plan b) (D : Layout I) (e : ℕ) :=
  e * ∑ z ∈ D.tags, P.unitTime (dim D.pairs z)

theorem duration_eq (P : Bank.Plan b) (D : Layout I) (e : ℕ) :
    duration P D e = 20+e*(74+34*D.V)+work P D e := by
  rw [duration,loopTime,passTime_eq,work]
  ring

theorem dispatch_le (P : Bank.Plan b) (D : Layout I) (e : ℕ) :
    charge P D e ≤ 8 + 135*e*D.V + work P D e := by
  rw [charge]
  split
  · omega
  · next h =>
    have h₁ : 1 ≤ D.V := by omega
    have h₂ : 1 ≤ e := by omega
    have h₃ : e ≤ e*D.V := Nat.le_mul_of_pos_right _ h₁
    rw [duration_eq]
    nlinarith only [h₂,h₃]

theorem partial_duration (P : Bank.Plan b) (C : Radix.Letters I)
    (Q : Pairs I) (e : ℕ) (hs : eligible S J) :
    duration P (Layout.restrictTo C Q hs) e =
      20+e*(74+34*S.card)+shearWork e P.unitTime Q J S := duration_eq ..

theorem partial_charge (P : Bank.Plan b) (C : Radix.Letters I)
    (Q : Pairs I) (e : ℕ) (hs : eligible S J) :
    charge P (Layout.restrictTo C Q hs) e ≤
      8+135*e*S.card + shearWork e P.unitTime Q J S := dispatch_le ..

theorem partial_bound (hp : Bank.Paid P C₀ α) (ha : 0 ≤ α)
    (C : Radix.Letters I) (Q : Pairs I) (e : ℕ) (hs : eligible S J) :
    (charge P (Layout.restrictTo C Q hs) e:ℝ) ≤
      8+(((C₀+135:ℕ):ℝ)*e*S.card*((J.card:ℝ)+1)^α) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (partial_charge P C Q e hs)
  have he := shearWork_le e (hp.law G) ha Q hs
  have hr := Real.one_le_rpow (by simp : (1:ℝ) ≤ (J.card:ℝ)+1) ha
  have h₁ := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (e:ℝ)*S.card)
  push_cast at h ⊢
  linarith

theorem partial_cap (hp : Bank.Paid P C₀ α) (ha : 0 ≤ α) (hc : C₀+135 ≤ l^q)
    (C : Radix.Letters I) (Q : Pairs I) (e : ℕ) (hs : eligible S J) :
    charge P (Layout.restrictTo C Q hs) e ≤ 8+denseCap e l q α S.card J.card := by
  rw [Nat.add_comm 8,← Nat.sub_le_iff_le_add,denseCap]
  apply Nat.le_floor
  have he := partial_bound hp ha C Q e hs
  by_cases h : 8 ≤ charge P (Layout.restrictTo C Q hs) e
  · rw [Nat.cast_sub h,Nat.cast_ofNat]
    have hc' : ((C₀+135:ℕ):ℝ) ≤ (l:ℝ)^q := by exact_mod_cast hc
    exact (sub_le_iff_le_add'.mpr he).trans (by gcongr)
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
    positivity

end BSV2.Appendix.Gen.Emit.Grid
