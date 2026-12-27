import BSV2.ShearSound
import BSV2.ShearPayment
import BSV2.LunaRateShearCeiling

/-! A uniform shear generator can serve any eligible resolution denominator. Only the proof of the word exponent uses a choice of an eventual upper bound. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor RAM.Tape RAM.Planes Cost Filter
variable {b : ℕ} [NeZero b] {α : ℝ} {t v K k a B L d n S : ℕ} {m s w : Mem}

namespace UniformShear
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Supply
variable (U : UniformShear b α)

noncomputable def wordDegree (c : ℕ) : ℕ := (U.ceiling_bound c).choose

noncomputable def provider (a : ℕ → ℕ) (cmd : Cmd) : Provider b where
  command := cmd
  driver := U.driver
  plan n S t := U.plan t (width n S)
  denominator := a
  time n S := U.prepTime (width n S)
  length n S := 1+U.bankWords (width n S)
  scratch n S := 3*size U.factor (width n S)
  exponent := U.wordDegree
  code _ _ _ := rfl
  base _ _ _ := rfl
  stop _ _ _ := rfl

theorem valid_of_prep (a : ℕ → ℕ) (ha : 0 ≤ α) (hpos : ∀ᶠ n in atTop, 0 < a n)
    (hpay : ∀ᶠ n in atTop, α ≤ (1:ℝ)/2+2*(1/(a n:ℝ))) (cmd : Cmd)
    (hu : ∀ {n S t B : ℕ} (s m : Mem), Large n S → (n+2)^3 ≤ B →
      t+(1+U.bankWords (width n S)) ≤ B →
      ceiling (t+1) U.factor (width n S) U.degree ≤ B → ∃ w,
        Cmd.Runs m (params s t (ell n) S) B (U.prepTime (width n S)) w cmd ∧
        Keeps t (1+U.bankWords (width n S)) m w ∧ U.Ready t (width n S) w) :
    (U.provider a cmd).Valid := by
  intro c r
  filter_upwards [hpos,hpay,U.sizes r,large_eventually,(U.ceiling_bound c).choose_spec,
    ell_to_top.eventually (eventually_ge_atTop (fastConstant b U.factor))] with n hpos' hpay' hs hl hc hf
  intro S hS p hp
  obtain ⟨ht,hw,hs'⟩ := hs S hS
  have h := hl S hS
  refine ⟨h,hp,hpos',ht,hw,hs',fun t => U.sound t _,?_,?_,?_⟩
  · exact fun _ _ hready => U.capacity hready le_rfl
  · intro t _ _
    exact (U.paid_at t _ ha (show α ≤ (U.provider a cmd).alpha n from hpay')).mono (hf.trans (ell_linear n (by decide : 1 ≤ 2)))
  · intro t h₀ u s
    have hdeg : U.wordDegree c ≤ p := (le_max_left ..).trans hp
    have hp₀ : c+2 ≤ p := (le_max_left ..).trans ((le_max_right ..).trans hp)
    have hfit := Nat.le_sub_one_of_lt (word_fits n (by omega : 0<p+2))
    have room : 1+U.bankWords (width n S) ≤ n :=
      ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (H_pos n))).trans hw).trans h.S_le
    refine hu s u h ((Nat.pow_le_pow_right (by omega) (by omega)).trans hfit) ?_ ?_
    · exact (Nat.le_add_right _ 2).trans ((add_room h₀ room).trans
        ((Nat.pow_le_pow_right (by omega) (by omega)).trans hfit))
    · exact (hc S hS t h₀).trans ((Nat.pow_le_pow_right (by omega)
        (hdeg.trans (Nat.le_add_right _ 2))).trans hfit)

end UniformShear

end BSV2.Appendix.Gen.Emit.Bank
