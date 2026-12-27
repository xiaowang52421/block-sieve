import BSV2.RAMMainInverse
import BSV2.RAMQuickKey

/-! Read the actual local-kernel weights from the compressed table.
Rows beyond the triple product are always the packed zero word. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}

noncomputable section

def Coeffs (x : Job p d b) (m : Mem) :=
  ArrayAt m (block x.n 9) (Gen.weightSize p d x.n x.L x.S) (Gen.weights x.ok d)

def panel (x : Job p d b) (r : x.Index) (i : x.WideIx) : V (p^(d+1)) x.lanes :=
  packGroup (Wave.weights x.design.data x.n) r i

def entry (x : Job p d b) (r : x.Index) (i : x.WideIx) :=
  block x.n 9+(r.val*12005+Layout.code (x.P.key x.n i.1.val))*x.U+i.2.val

variable {x : Job p d b} {m w : Mem} {t k : ℕ}

theorem coeffs (x : Job p d b) : x.Coeffs x.m := x.tables.functional

theorem Coeffs.left (h : x.Coeffs m) (hk : Keeps t k m w) (he : block x.n 10 ≤ t) :
    x.Coeffs w :=
  ArrayAt.left h hk ((Nat.add_le_add_left x.tables.fits _).trans
    ((Recovery.gap_vec _ (by decide : 9<10)).le.trans he))

theorem panel_at (r : x.Index) (i : x.WideIx) (s : Fin x.lanes) :
    x.panel r i s =
      if r.val*x.lanes+s.val<Seed.period x.n p x.L x.S then
        if i.1.val<3*x.Q then x.design.data.prepared x.n (r.val*x.lanes+s.val) i.1.val i.2.val
        else 0
      else 0 := by
  let k := r.val*x.lanes+s.val
  let y := if i.1.val<3*x.Q then x.design.data.prepared x.n k i.1.val i.2.val else 0
  change (if _h : k<Seed.period x.n p x.L x.S then y else 0) = _
  by_cases h : k<Seed.period x.n p x.L x.S
  · exact (dite_eq_left h).trans (ite_eq_left h).symm
  exact (dite_eq_right h).trans (ite_eq_right h).symm

theorem panel_zero (r : x.Index) (i : x.WideIx) (hi : ¬ i.1.val < 3*x.Q) : x.panel r i=0 := by
  funext s
  rw [panel_at,ite_eq_right hi,ite_self]; rfl

theorem Coeffs.read (h : x.Coeffs m) (r : x.Index) (i : x.WideIx)
    (hi : i.1.val < 3*x.Q) : Rep (x.panel r i) (m (x.entry r i)) := by
  have a : m (x.entry r i) = Gen.weightWord x.ok d r.val
      (Layout.code (x.P.key x.n i.1.val)) i.2.val :=
    Gen.weight_read x.ok h r.isLt (Layout.code_lt _) i.2.isLt
  rw [a]
  have e : x.panel r i = fun s : Fin x.lanes =>
      let k := r.val*x.lanes+s.val
      if k<Seed.period x.n p x.L x.S then x.design.data.prepared x.n k i.1.val i.2.val else 0 := by
    funext s
    rw [panel_at,ite_eq_left hi]
  rw [e]
  exact Gen.packed_weight x.ok d r.val i.1.val i.2.val

end
end BSV2.RAM.Main.Job
