import BSV2.AppendixScaleFactorySliceCost

/-! The dense part of a scan pays bounded linear traffic. A single
increment in the exponent absorbs the traffic and the two layout changes. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize)
open Gen.Emit.Grid.Clock.Mirror (weights)
variable {b B U l G F N t p e i n : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {d : Ports} {xs : List (Layer I E)} {P : Bank.Plan b} {L u z f R k : ℕ}
variable {T : ∀ i, Sync.Match (I i)} {a j D ell o g p₀ : ℕ}
variable {A : ∀ i, ℕ → Sync.Tick E (I i)} {M : Tensor.Family I E}
variable {A₀ q : ℕ} {α : ℝ}
namespace Slice

theorem cap_scale {h c V : ℕ} (he : c≤ell) :
    c*denseCap U ell q α V h≤denseCap U ell (q+1) α V h := by
  apply Nat.le_floor
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left (denseCap_law U ell q α V h)
    (Nat.cast_nonneg c)).trans
  rw [pow_succ']
  have hc : (c:ℝ)≤ell := by exact_mod_cast he
  calc
    _ ≤ (ell:ℝ)*(ell^q*U*V*((h:ℝ)+1)^α) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

theorem physical_cap {h : ℕ} (hU : 0<U) (hN : 0<N) (hα : 0≤α)
    (he : 112≤ell^q) (hbig : 5≤ell) :
    132+224*(U*N)+denseCap U ell q α N h≤denseCap U ell (q+1) α N h := by
  have h₁ := transfer_cap (D:=h) hU hN le_rfl hα he
  rw [Nat.mul_comm N U] at h₁
  have h₂ := cap_scale (U:=U) (α:=α) (h:=h) (q:=q) (V:=N) hbig
  omega

theorem wider_cap {h V : ℕ} (hbig : 5≤ell) :
    denseCap U ell q α V h≤denseCap U ell (q+1) α V h := by
  simpa only [one_mul] using cap_scale (U:=U) (α:=α) (h:=h) (q:=q) (V:=V)
    (by omega : 1≤ell)

theorem high_ell {m S : ℕ} (h : Bank.Large m S) : 5≤BSV2.ell m := by
  by_contra! hc
  have h₁ := Nat.pow_le_pow_right (by decide : 0<2) hc.le
  have h₂ := (Cost.height_lt m).trans_le h₁
  have h₃ := h.height
  omega

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

