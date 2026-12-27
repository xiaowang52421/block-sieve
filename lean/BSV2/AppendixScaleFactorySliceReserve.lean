import BSV2.AppendixScaleFactorySliceCold

/-! The scratch upper limit is the input resolution S. Its use avoids
precomputing lengths, cap widths or bank-dependent addresses in the caller. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit Cost Supply Filter
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Clock.Mirror (weights)
variable {b G F N U n k X a R L p r m S d t c l j D B : ℕ}
variable {u v s : Mem} {f : Provider b} {P : Bank.Plan b}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {C : Radix.Letters I} {T : ∀ i, Sync.Match (I i)}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {A : ∀ i, ℕ → Sync.Tick E (I i)} {M : Tensor.Family I E}

namespace Provider

def reserve (f : Provider b) : Provider b := {f with scratch := fun _ S => S}

theorem Prepared.reserve (h : f.Prepared m S c p r) : f.reserve.Prepared m S c p r := by
  refine ⟨h.large,h.fits,h.positive,h.time,h.length,le_rfl,h.sound,?_,h.paid,h.prepare⟩
  intro t v hv i hi
  obtain ⟨hi,hz⟩ := h.capacity t v hv i hi
  exact ⟨hi,hz.trans h.scratch⟩

theorem Calibrated.reserve (h : f.Calibrated m S c p r d G F N U n) :
    f.reserve.Calibrated m S c p r d G F N U n :=
  ⟨h.bank.reserve,h.grid,h.small,h.cost⟩

end Provider
namespace Slice

def boardAt (m c t : ℕ) := t+(m+2)^(c+1)
def dataAt (m c t : ℕ) := boardAt m c t+(m+2)^(c+3)
def endAt (m c t : ℕ) := t+(m+2)^(c+5)
def degree (f : Provider b) (c : ℕ) := max (f.power c) (c+6)

theorem block_size (m c : ℕ) : 4*((m+2)^c*m)≤(m+2)^(c+3) := by
  rw [pow_add,mul_left_comm]
  exact Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (m^3),Nat.zero_le (m^2)])

theorem reserve_length (m c : ℕ) :
    (m+2)^(c+1)+(m+2)^(c+3)+(m+2)^c*m≤(m+2)^(c+5) := by
  have h₁ := Nat.pow_le_pow_right (show 0<m+2 by omega) (show c+1≤c+3 by omega)
  have h₂ := block_size m c
  have h₃ := Nat.mul_le_mul_left ((m+2)^(c+3)) (show 3≤(m+2)^2 by nlinarith)
  rw [← pow_add,show c+3+2=c+5 by omega] at h₃
  omega

theorem end_bound (ht : t≤(m+2)^c) (hp : c+6≤p) :
    endAt m c t≤(m+2)^p := by
  have h₁ := ht.trans (Nat.pow_le_pow_right (by omega) (show c≤c+5 by omega))
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0<m+2) hp)
  have h₂ := Nat.mul_le_mul_left ((m+2)^(c+5)) (show 2≤m+2 by omega)
  rw [← pow_succ,show c+5+1=c+6 by omega] at h₂
  unfold endAt
  omega

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

