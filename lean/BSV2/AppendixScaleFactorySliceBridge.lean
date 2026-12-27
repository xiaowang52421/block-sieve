import BSV2.AppendixScaleFactorySliceInvoice

/-! The physical bounds, both summands of the scan, cache preparation,
and tag generation now use the same parameter choice and word length. -/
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

open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice
namespace Provider

theorem Calibrated.bounds [NeZero b] [NeZero L]
    (h : f.Calibrated m S c p r d G F N U n)
    (ha : a≤(m+2)^p) (hk : k≤(m+2)^p) (hL : L≤Boundary.lanes b (H m))
    (hl : l=2 ∨ l=3) (hunit : IsUnit (l:ZMod b))
    (hbase : (f.plan m S t).stop≤a) (hD : 0<D) (hj : j<G/D)
    (hr : (f.plan m S t).ready u) :
    Bounds (f.plan m S t) (2^RAM.wordBits m (p+2)-1) L l a G F N U n k
      (f.scratch m S) D j (ell m) := by
  have env := h.small.envelope
  exact ⟨env.size,env.order,env.stride,hl,hunit,hbase,h.bank.covers hr h.grid,hD,hj,
    h.bank.sound t,h.small.word h.bank.large ha hk h.bank.scratch h.bank.modulus hL⟩

theorem Calibrated.startup (h : f.Calibrated m S c p r d G F N U n) :
    6+f.time m S+Mode.upfront b G N U n≤S/H m^r := by
  let Z := setup b G N U (2*n)+116
  let h₀ := H m
  let Y := S/h₀^(r+1)
  have h₁ : f.time m S≤Y :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos (H_pos m))).mpr h.bank.time
  have h₂ : Z≤Y := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (H_pos m))).mpr
    exact (Nat.mul_le_mul_left Z (Nat.pow_le_pow_right (H_pos m)
      (show r+1≤r+2 by omega))).trans h.small.cheap
  have h₃ : tagTime n≤Z := by
    have h₄ := Nat.mul_le_mul_left (2*n) (show 580≤buildCharge b G N U by
      unfold buildCharge;omega)
    unfold Z setup tagTime
    omega
  have h₅ := Nat.mul_le_mul_left Y (show 5≤H m by have := h.bank.large.height;omega)
  have hx : 6+f.time m S+Mode.upfront b G N U n≤Y*H m := by
    unfold Mode.upfront
    unfold Z at *
    omega
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (H_pos m))).mpr
  apply (Nat.mul_le_mul_right _ hx).trans
  rw [Nat.mul_assoc,← pow_succ']
  exact Nat.div_mul_le_self _ _
end Provider

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

