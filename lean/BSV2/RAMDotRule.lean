import BSV2.RAMDotRows
import BSV2.RAMDotGuard

/-! Site-dependent linear maps on a sequence of packed groups, with a support test and explicit per-term queries. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes Finset
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a n m R : X → ℕ} {v w : ∀ x, V b (L x)} {r : X → ZMod b}

open RowMem
variable {K N U G src dst : X → ℕ}
  {S : ∀ x, Finset (Fin (N x))}
  {W : ∀ x, Fin (N x) → Fin (K x) → Fin (R x) → ZMod b}
  {D : ∀ x, Rows b (L x) (R x*G x) (N x) (U x)}

namespace Mixer

def mix {L N K R G U : ℕ} (S : Finset (Fin N)) (W : Fin N → Fin K → Fin R → ZMod b)
    (D : Rows b L (R*G) N U) : Rows b L (K*G) N U :=
  fun i j => if j.1 ∈ S then
    ∑ r : Fin R, ((fun l => W j.1 i.divNat r * D (digit r i.modNat) j l) : V b L)
    else 0

def fee (N K R G U A : ℕ) := K*G*(A*R+N)*U

theorem visits_sum {N : ℕ} (S : Finset (Fin N)) (R : ℕ) :
    (∑ j : Fin N, (visits (j∈S) R+1)) = S.card*R+N := by
  rw [sum_add_distrib]
  simp only [visits,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one]

structure Source (Γ : Frame X) (dst area N K R : X → ℕ) (S : ∀ x, Finset (Fin (N x)))
    (W : ∀ x, Fin (N x) → Fin (K x) → Fin (R x) → ZMod b) : Prop where
  test : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ ⦃j : ∀ y, Fin (N (f y))⦄, Quick Δ (fun y => (j y).val) →
    (∀ y, Keeps (dst (f y)) (area (f y)) (Γ.mem (f y)) (Δ.mem y)) →
    Test Δ (fun y => j y ∈ S (f y))
  value : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ ⦃j : ∀ y, Fin (N (f y))⦄ ⦃k : ∀ y, Fin (K (f y))⦄ ⦃r : ∀ y, Fin (R (f y))⦄,
    Quick Δ (fun y => (j y).val) → Quick Δ (fun y => (k y).val) → Quick Δ (fun y => (r y).val) →
    (∀ y, j y ∈ S (f y)) →
    (∀ y, Keeps (dst (f y)) (area (f y)) (Γ.mem (f y)) (Δ.mem y)) →
    Quick Δ (fun y => (W (f y) (j y) (k y) (r y)).val)

end Mixer

end BSV2.RAM
