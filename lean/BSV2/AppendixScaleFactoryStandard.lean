import BSV2.AppendixScaleFactoryProvider

/-! The fixed denominator is four. The standard driver has no bank pages,
and its only initialization is a charged skip. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit Cost Supply Filter
variable {b G F N U n k X a R L p r m S d t : ℕ}

namespace Provider

def classical (b : ℕ) : Provider b where
  command := .skip
  driver := Bank.simple b
  plan m S t := Bank.standard b t (Bank.topWidth (ell m) S)
  denominator _ := 4
  time _ _ := 1
  length _ _ := 0
  scratch m S := Bank.limit (ell m) S
  exponent _ := 0
  code _ _ _ := rfl
  base _ _ _ := rfl
  stop _ _ _ := rfl

theorem classical_alpha (b m : ℕ) : (classical b).alpha m=1 := by
  norm_num [alpha,classical]

theorem classical_valid (b : ℕ) [NeZero b] : (classical b).Valid := by
  intro c r
  filter_upwards [Bank.large_eventually,
    ell_to_top.eventually (eventually_ge_atTop (r+Bank.classicConstant b))] with m hl he
  intro S hs p hp
  have h := hl S hs
  refine ⟨h,hp,by exact (by decide : 0<4),?_,?_,Bank.Large.limit_le ..,
    fun t => Bank.standard_sound t _,?_,?_,?_⟩
  · change 1*H m^r ≤ S
    rw [one_mul]
    exact (Bank.power_le_padding (by omega : r≤ell m)).trans h.padded
  · exact (Nat.zero_mul _).le.trans (Nat.zero_le _)
  · intro t _ _ k hk
    exact ⟨Nat.le_log_of_pow_le (by decide) hk,hk⟩
  · intro t _ _
    rw [classical_alpha]
    exact (Bank.standard_paid b t _).mono
      ((show Bank.classicConstant b ≤ ell m by omega).trans (ell_linear _ (by decide)))
  · intro t _ u s
    exact ⟨u,Trace.good_pay u (Nat.zero_le _) 1,fun _ _ => rfl,trivial⟩

end Provider

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

