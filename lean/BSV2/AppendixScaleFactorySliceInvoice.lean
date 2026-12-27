import BSV2.AppendixScaleFactorySliceCap

/-! A common majorant for an entire grid or one complete two-portion
scan. There is no charge proportional to N per layer and group. -/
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
namespace Mode
variable (op : Mode)

noncomputable def transform (U ell q : ℕ) (α : ℝ) (w : ∀ i, I i → ℤ) (D j : ℕ) :=
  match op with
  | .dense flip => denseCap U ell q α (total I) ((entire flip).axes (chunk G D j)).card
  | .scan => SparseCount.scan (denseCap U ell q α) w ell D j

def upfront (b G N U n : ℕ) := 46+tagTime n+2*(setup b G N U (2*n)+116)

omit [∀ i, DecidableEq (I i)] in
theorem invoice (w : ∀ i, I i → ℤ) (hU : 0<U) (hN : 0<total I)
    (hα : 0≤α) (he : 112≤ell^q) (hbig : 5≤ell) :
    siteOverhead k (total I) U+tagTime n+op.table b U n k ell q α w D j ≤
      upfront b G (total I) U n+k*op.transform U ell (q+1) α w D j := by
  have hc (h : ℕ) := Nat.mul_le_mul_left k (physical_cap (h:=h) hU hN hα he hbig)
  cases op with
  | dense flip =>
    have h := hc ((entire flip).axes (chunk G D j)).card
    dsimp only [siteOverhead,table,portion,transitTime,blankTime,upfront,transform]
    rw [Nat.mul_comm (total I) U]
    nlinarith only [h,Nat.zero_le (setup b G (total I) U (2*n)),
      Nat.zero_le k,Nat.zero_le (k*(U*total I))]
  | scan =>
    have h := hc D
    let V := (hits w (chunk G D j) ell).card
    have hv : V≤total I := card_le_univ _
    have ht := Nat.mul_le_mul_left k (Nat.mul_le_mul_right U hv)
    have hr := Nat.mul_le_mul_left k (wider_cap (U:=U) (α:=α) (h:=G-D) (V:=V) (q:=q) hbig)
    dsimp only [siteOverhead,table,portion,transitTime,blankTime,upfront,transform,SparseCount.scan]
    unfold Grid.total at *
    unfold V at *
    nlinarith only [h,ht,hr]

end Mode

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

