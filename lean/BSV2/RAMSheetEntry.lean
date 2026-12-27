import BSV2.RAMSheetWeight

/-! A zero word flags an inactive address. An active coefficient w is stored as 1+w, including the zero coefficient. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable [Fact (1<p^(d+1))]

variable {z : WideJob p d b} {v : Request} {β i : ℕ}

def spanSize (z : WideJob p d b) (v : Request) (β : ℕ) :=
  blockCount z v β * (samples z v * aux z v)

abbrev Place (z : WideJob p d b) (v : Request) (β : ℕ) :=
  OutputAt z v β × InputAt z v

def placeKey (z : WideJob p d b) (v : Request) (β : ℕ) :
    Place z v β ≃ Fin (spanSize z v β) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

omit [Fact (1<p^(d+1))] in
theorem key_number (t : OutputAt z v β) (c : InputAt z v) :
    (placeKey z v β (t,c)).val =
      c.2.val + aux z v*c.1.val + samples z v*aux z v*t.val := rfl

omit [Fact (1<p^(d+1))] in
theorem AtScale.span_pos (e : AtScale z v β i) : 0<spanSize z v β :=
  Nat.mul_pos (SparseCount.need_pos ..)
    (Nat.mul_pos ((SparseCount.need_pos ..).trans_le e.count) (Curve.rank_pos ..))

def AtScale.ticket (e : AtScale z v β i) (x : AddressAt z) (w : Place z v β) : ℕ :=
  if hx : x ∈ rowsAt z v β i then ((e.matrixAt x hx w.1 w.2).val+1) else 0

theorem AtScale.active (e : AtScale z v β i) (x : AddressAt z) (w : Place z v β) :
    0 < e.ticket x w ↔ x ∈ rowsAt z v β i := by
  unfold ticket
  split <;> simp_all only [Nat.zero_lt_succ,lt_self_iff_false]

theorem AtScale.payload (e : AtScale z v β i) (x : AddressAt z) (hx : x ∈ rowsAt z v β i)
    (t : OutputAt z v β) (c : InputAt z v) :
    e.ticket x (t,c)-1 = (e.matrixAt x hx t c).val := by
  rw [ticket,dite_eq_left hx,Nat.add_sub_cancel]

end WideJob
end

end BSV2.RAM.Main.Job
