import BSV2.RAMFrontRows

/-! The source, destination and temporary addresses of the bitmap scan are computed from one register index. -/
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
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}
variable {D A₀ B : ∀ y, Plate (u y)} {R S len : X → ℕ}

variable {rev : Bool} {base i j : X → ℕ}

theorem flagRow_frozen (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hb : Frozen Γ base) (hi : Frozen Γ i) :
    Frozen Γ (fun y => flagRow (u y) (base y) (i y)) :=
  hb.add (hi.mul (point_count (u:=u) t))

def nextTrail (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hb : Frozen Γ base) (hi : Frozen Γ i)
    (h : ∀ y, FlagRows (u y) rev (j y) (base y) (i y) (Γ.mem y)) :
    Trail Γ u (fun y => flagRow (u y) (base y) (i y))
      (fun y => flagRow (u y) (base y) (i y+1)) (fun y => flagRow (u y) (base y) (i y+2))
      (fun y => frontier (u y) rev (j y) (i y)) := by
  refine ⟨t,⟨flagRow_frozen (u:=u) t hb hi,?_,?_,fun y => h y _ le_rfl⟩,
    flagRow_frozen (u:=u) t hb (hi.add (.const 1)),
    flagRow_frozen (u:=u) t hb (hi.add (.const 2)),?_⟩
  · intro y
    exact (flagRow_next _ _ _).symm.le.trans (flagRow_le _ _ (Nat.le_succ _))
  · exact fun _ => .inl (flagRow_next _ _ _).symm.le
  exact fun _ => (flagRow_next _ _ _).symm.le

end WideJob
end

end BSV2.RAM.Main.Job
