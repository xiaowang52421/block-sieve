import BSV2.AppendixScaleFactoryStandard

/-! The adaptive command physically prepares every component of the
shared cache. Neither its syntax nor the replay driver depends on m,S. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit Cost Supply Filter
variable {b G F N U n k X a R L p r m S d t : ℕ}

namespace Provider
variable {A : Gen.Machines b} (D : Gen.Suite A) (M : ∀ i, Bank.Component A i) (i : Part b)

def adaptive : Provider i.modulus where
  command := Bank.install D M
  driver := Bank.rapid i
  plan := Bank.optimized D i
  denominator := Cost.den D.registry.spent
  time := Bank.total D M
  length := Bank.length b
  scratch n S := 3*Bank.wordsUsed n S
  exponent c := Bank.wordPower M (c+2+2)
  code _ _ _ := rfl
  base _ _ _ := rfl
  stop _ _ _ := rfl

theorem adaptive_alpha (m : ℕ) :
    (adaptive D M i).alpha m=stageRate (Cost.stage D.registry.spent m) := by
  simp only [alpha,adaptive,Cost.den,stageRate,Nat.cast_mul,Nat.cast_ofNat]

theorem cache_scratch (h : Bank.Large m S)
    (hs : Bank.length b m S*H m^(r+1)≤S) :
    3*Bank.wordsUsed m S≤S := by
  have he : Bank.wordsUsed m S≤Bank.length b m S :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos b)).trans (Nat.le_add_left _ 2)
  have hh := h.height
  rw [Nat.mul_comm 3]
  exact (Nat.mul_le_mul he ((show 3≤H m by omega).trans
    (Nat.le_self_pow (Nat.succ_ne_zero _) _))).trans hs

theorem adaptive_valid : (adaptive D M i).Valid := by
  intro c r
  filter_upwards [Bank.large_eventually,Bank.installed D M c (r+1),
    Bank.eventual_compatibility b,completed D.registry.spent] with m hl hc he hstage
  intro S hs p hp
  have h := hl S hs
  obtain ⟨ht,hL,hr⟩ := hc S hs
  have hpow := Nat.pow_le_pow_right (H_pos m) (Nat.le_succ r)
  have hden : 0<Cost.den D.registry.spent m := by
    unfold Cost.den
    have := hstage.1
    omega
  refine ⟨h,hp,hden,(Nat.mul_le_mul_left _ hpow).trans ht,
    (Nat.mul_le_mul_left _ hpow).trans hL,cache_scratch h hL,
    Bank.optimized_sound D i m S,?_,?_,?_⟩
  · intro t v hv
    exact Grid.Clock.rapid_capacity i (U:=D) (n:=m) (S:=S) (t:=t) hv le_rfl
  · intro t v hv
    rw [adaptive_alpha]
    exact he.2 D (S:=S) (t:=t) (m:=v) hv i
  · intro t ht u s
    have h₁ : Bank.wordPower M (c+2+2)≤p := (le_max_left ..).trans hp
    have h₂ := Nat.pow_le_pow_right (show 0<m+2 by omega)
      (show Bank.wordPower M (c+2+2)≤p+2 by omega)
    exact hr t _ ht (Nat.le_sub_one_of_lt (h₂.trans_lt
      (word_fits m (by omega : 0<p+2)))) u s

end Provider

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

