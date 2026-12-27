import BSV2.LunaScaleGridCoordinate
import BSV2.LunaScaleGridRank

/-! Visit the two coordinate indices of a local matrix block. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit Finset
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {src dst loc : X → ℕ} {D : ∀ i, Plate (u i)}
variable {M : ∀ i, MapAt (u i)} {x y : ∀ i, AddressAt (u i)}
theorem Entries.scope {Y : Type} {Δ : Frame Y} {g : Y → X}
    (a : Entries Γ u M x y) (v : Live Γ Δ g) :
    Entries Δ (fun i => u (g i)) (fun i => M (g i)) (fun i => x (g i)) (fun i => y (g i)) :=
  fun _ _ _ t => a (v.trans t)
def edgeBlock (adj : Bool) (z : WideJob p d b) (M : MapAt z) (D : Plate z)
    (x y : AddressAt z) : Plate z :=
  ∑ j : Fin (rankAt z), ∑ k : Fin (rankAt z), edgePlateStep adj z M D x y j k

variable [hp : Fact p.Prime]
theorem EdgeSpace.block (E : EdgeSpace Γ u src dst loc D)
    (adj : Bool) (e : Entries Γ u M x y)
    (hx : Frozen Γ (fun i => (code (u i) (x i)).val))
    (hy : Frozen Γ (fun i => (code (u i) (y i)).val)) :
    Accrues Γ u dst loc (fun i => (u i).val.packs)
      (fun i => edgeBlock adj (u i) (M i) (D i) (x i) (y i)) := by
  unfold edgeBlock
  refine Accrues.rankSum (u:=u) (K:=fun i j =>
    ∑ k, edgePlateStep adj (u i) (M i) (D i) (x i) (y i) j k) E.live ?_
  intro Y Δ f v H j hj
  have L := E.scope v H
  refine Accrues.rankSum (u:=fun i => u (f i)) (K:=fun i k =>
    edgePlateStep adj (u (f i)) (M (f i)) (D (f i)) (x (f i)) (y (f i)) (j i) k) L.live ?_
  intro Z Θ g r G k hk
  exact (L.scope r G).coordinate adj (e.scope (v.trans r)) (hx.scope (v.trans r))
    (hy.scope (v.trans r)) (fun i => j (g i)) k (hj.scope r) hk

end
end BSV2.RAM.GridRun.Job.WideJob


