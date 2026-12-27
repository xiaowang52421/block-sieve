import BSV2.RAMSheetCoderBill
import BSV2.RAMVanderReady

/-! A three-word size header and the reusable geometric coefficient tables in ordinary RAM. -/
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

open RowMem
variable {z : WideJob p d b} {v : Request} {β i J : ℕ}
  {m : Mem} {a : ℕ}
variable {g : Fin v.groups} {l : Fin z.val.lanes}
open Appendix.Product.Machine (Vectors)
open Gen.Curve (rootAt)
omit [Fact (1<p^(d+1))]

def preparedAt (z : WideJob p d b) (v : Request) (a : ℕ) (w : Mem) :=
  Hankel.bank (Curve.basis p d (samples z v)) (rootAt p d _) (samples z v) a w

def endBank (z : WideJob p d b) (v : Request) (a : ℕ) :=
  Hankel.edge (aux z v) (samples z v) a

def title (z : WideJob p d b) (v : Request) (β a : ℕ) (m : Mem) :=
  m a=blockCount z v β ∧ m (a+1)=samples z v ∧ m (a+1+1)=aux z v ∧
    preparedAt z v (a+1+1+1) m

theorem prep_retain {w : Mem} {c : ℕ} (h : preparedAt z v a m)
    (hw : Above c m w) (hc : endBank z v a ≤ c) : preparedAt z v a w := by
  let r := aux z v
  let s := samples z v
  have persist {t : ℕ} {W : Hankel.Labels r → ℕ → ZMod (p^(d+1))}
      (hk : Hankel.StoredAt m t (2*s) W) (he : t+Hankel.length r s ≤ c) :
      Hankel.StoredAt w t (2*s) W := by
    intro i j hj
    exact (hw.read ((Nat.add_lt_add_left (Appendix.Product.Machine.linear_lt i.isLt hj) t).trans_le
      he)).trans (hk _ _ hj)
  exact ⟨persist h.1 (((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans hc),
    persist h.2.1 ((Nat.le_add_right ..).trans hc),persist h.2.2 hc⟩

theorem prep_le (z : WideJob p d b) (v : Request) (a : ℕ) :
    a≤endBank z v a :=
  ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)

end WideJob
end

end BSV2.RAM.Main.Job
