import BSV2.AppendixScaleFactorySliceSite

/-! Split the setup, compact traffic, zeroing, matrix execution and
outer transposition. The second compact transfer is charged only on hits. -/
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

def transitTime (k U V : ℕ) := k*(36+76*(V*U))

noncomputable def portion (b G N U n k V h ell q : ℕ) (α : ℝ) :=
  setup b G N U (2*n)+116+transitTime k U V+blankTime N U k+
    k*denseCap U ell q α V h

variable (mode : Slice)

omit [CommRing E] [Algebra (ZMod b) E] in
theorem portion_bound (w : ∀ i, I i → ℤ)
    (h : Bounds P B L l a G F (total I) U n k R D j ell)
    (hp : Bank.Paid P A₀ α) (hα : 0≤α)
    (hcost : (2*n)*adjustedRate b U A₀≤ell^q)
    (A : ∀ i, ℕ → Sync.Tick E (I i)) :
    let J := chunk G D j
    mode.exactTime P A w a F U n k D j ell ≤
      portion b G (total I) U n k (mode.sites w J ell).card (mode.axes J).card ell q α := by
  let y := board a G F (total I) U (2*n) k
  have hc : (layers A n).length*adjustedRate b U A₀≤ell^q := by rwa [layers_length]
  have he := dense_charge (d:=y.ports) (k:=k) (mode.closed w (chunk G D j) ell)
    hp hα h.order h.size h.stride hc
  rw [layers_length] at he
  dsimp only [exactTime,portion,transitTime]
  apply (Nat.add_le_add_right he (blankTime (total I) U k)).trans_eq
  ring

namespace Mode
variable (op : Mode)

noncomputable def table (b U n k ell q : ℕ) (α : ℝ) (w : ∀ i, I i → ℤ) (D j : ℕ) :=
  let J := chunk G D j
  let N := total I
  let V := (hits w J ell).card
  match op with
  | .dense flip => portion b G N U n k N ((entire flip).axes J).card ell q α
  | .scan => 2+(portion b G N U n k N D ell q α+portion b G N U n k V (G-D) ell q α)

omit [CommRing E] [Algebra (ZMod b) E] in
theorem table_bound (w : ∀ i, I i → ℤ)
    (h : Bounds P B L l a G F (total I) U n k R D j ell)
    (hp : Bank.Paid P A₀ α) (hα : 0≤α)
    (hcost : (2*n)*adjustedRate b U A₀≤ell^q)
    (A : ∀ i, ℕ → Sync.Tick E (I i)) :
    op.measured P A w a F U n k D j ell≤op.table b U n k ell q α w D j := by
  cases op with
  | dense flip =>
    have he := (entire flip).portion_bound w h hp hα hcost A
    simpa only [measured,table,sites,Finset.card_univ,Grid.total] using he
  | scan =>
    have he := (entire false).portion_bound w h hp hα hcost A
    have hr := restricted.portion_bound w h hp hα hcost A
    have hj := chunk_card h.width h.index
    simp only [sites,axes,Finset.card_univ,hj] at he
    simp only [sites,axes,card_compl,Fintype.card_fin,hj] at hr
    exact Nat.add_le_add_left (Nat.add_le_add he hr) _

end Mode

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

