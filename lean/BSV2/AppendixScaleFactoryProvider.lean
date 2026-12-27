import BSV2.AppendixScaleFactoryAllowance

/-! A provider specifies a single preparatory command and a single
driver. Its plan is a proof object indexed by the actual resolution.
This separates the initial physical installation from repeated uses. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit Cost Supply Filter
variable {b G F N U n k X a R L p r m S d t : ℕ}

structure Provider (b : ℕ) where
  command : Cmd
  driver : Bank.Driver
  plan : ℕ → ℕ → ℕ → Bank.Plan b
  denominator : ℕ → ℕ
  time : ℕ → ℕ → ℕ
  length : ℕ → ℕ → ℕ
  scratch : ℕ → ℕ → ℕ
  exponent : ℕ → ℕ
  code : ∀ m S t, (plan m S t).driver = driver
  base : ∀ m S t, (plan m S t).base = t
  stop : ∀ m S t, (plan m S t).stop = t+length m S

namespace Provider
variable (f : Provider b)

noncomputable def alpha (m : ℕ) : ℝ := 1/2+2*(1/(f.denominator m:ℝ))

theorem nonneg (m : ℕ) : 0≤f.alpha m := by unfold alpha;positivity

def power (c : ℕ) := max (f.exponent c) (max (c+2) b)

structure Prepared (m S c p r : ℕ) : Prop where
  large : Bank.Large m S
  fits : f.power c ≤ p
  positive : 0<f.denominator m
  time : f.time m S*H m^r≤S
  length : f.length m S*H m^r≤S
  scratch : f.scratch m S≤S
  sound : ∀ t, (f.plan m S t).Sound
  capacity : ∀ t, ∀ v : Mem, (f.plan m S t).ready v →
    Grid.Clock.capacity (f.plan m S t) (Bank.limit (ell m) S) (f.scratch m S)
  paid : ∀ t, ∀ v : Mem, (f.plan m S t).ready v →
    Bank.Paid (f.plan m S t) (ell m^2) (f.alpha m)
  prepare : ∀ t, t ≤ (m+2)^c → ∀ u s : Mem, ∃ v,
    Cmd.Runs u (Bank.params s t (ell m) S) (2^RAM.wordBits m (p+2)-1)
      (f.time m S) v f.command ∧
    Keeps t (f.length m S) u v ∧ (f.plan m S t).ready v

def Valid : Prop :=
  ∀ c r, ∀ᶠ m in atTop, ∀ S, Resolution m S → ∀ p, f.power c≤p → f.Prepared m S c p r

variable {f} {c : ℕ}

theorem Prepared.modulus (h : f.Prepared m S c p r) : b≤p+2 := by
  have := h.fits
  unfold power at this
  omega

theorem Prepared.bound (h : f.Prepared m S c p r) (ht : t≤(m+2)^c) :
    (f.plan m S t).stop ≤ (m+2)^p := by
  rw [f.stop]
  have hl := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (H_pos m))).trans h.length
  have hk := h.fits
  unfold power at hk
  exact (Nat.le_add_right _ 2).trans ((Bank.add_room ht (hl.trans h.large.S_le)).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))

theorem Prepared.covers (h : f.Prepared m S c p r) {v : Mem}
    (hv : (f.plan m S t).ready v) (hn : N≤Bank.limit (ell m) S) :
    Grid.Clock.capacity (f.plan m S t) N (f.scratch m S) :=
  fun k hk => h.capacity t v hv k (hk.trans hn)

end Provider

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

