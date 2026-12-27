import BSV2.LunaScaleGridCandidate
import BSV2.LunaScaleGridBitmap

/-! Scan the candidate list only at marked source addresses. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit BSV2.SparseCount
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d} {X : Type} {Γ : Frame X}
variable {u : X → WideJob p d b} {src dst loc s addr : X → ℕ}
variable {D : ∀ i, Plate (u i)} {P : ∀ i, AxisPlan (u i)} {M : ∀ i, MapAt (u i)}
variable {a : ∀ i, Fin (points (u i))} {U : ∀ i, Finset (AddressAt (u i))}
def sourceBlock (adj : Bool) (z : WideJob p d b) (P : AxisPlan z) (M : MapAt z)
    (β : ℕ) (D : Plate z) (a : Fin (points z)) :=
  ∑ w : Fin (moveCount z β), contribution adj z P M β D a w

theorem EdgeSpace.source [hp : Fact p.Prime] (E : EdgeSpace Γ u src dst loc D)
    (adj : Bool) (N : Enumeration Γ u P M s) (ha : Frozen Γ (fun i => (a i).val)) :
    Accrues Γ u dst loc (fun i => ∑ _ : Fin (moveCount (u i) (s i)), ((u i).val.packs+1))
      (fun i => sourceBlock adj (u i) (P i) (M i) (s i) (D i) (a i)) := by
  refine Accrues.sum (u:=u) (U:=fun i _ => (u i).val.packs)
    (K:=fun i w => contribution adj (u i) (P i) (M i) (s i) (D i) (a i) w) N.count ?_
  intro Y Δ f t H w hw
  exact (E.scope t H).candidate (a:=fun i => a (f i)) (w:=w) adj (N.scope t) (ha.scope t) hw

def selectedBlock (adj : Bool) (z : WideJob p d b) (P : AxisPlan z) (M : MapAt z)
    (β : ℕ) (S : Finset (AddressAt z)) (D : Plate z) (a : Fin (points z)) : Plate z :=
  if (code z).symm a ∈ S then sourceBlock adj z P M β D a else 0

variable {addr size : X → ℕ} {U : ∀ y, Finset (AddressAt (u y))}

theorem EdgeSpace.select [hp : Fact p.Prime] (E : EdgeSpace Γ u src dst loc D)
    (adj : Bool) (N : Enumeration Γ u P M s)
    (F : Bitmap Γ u addr dst (fun i => extent (u i)) loc U)
    (ha : Frozen Γ (fun i => (a i).val)) :
    Accrues Γ u dst loc (fun i => if (code (u i)).symm (a i) ∈ U i then
      ∑ _ : Fin (moveCount (u i) (s i)), ((u i).val.packs+1) else 0)
      (fun i => selectedBlock adj (u i) (P i) (M i) (s i) (U i) (D i) (a i)) := by
  refine Accrues.guard (P:=fun i => (code (u i)).symm (a i) ∈ U i)
    (R:=fun i => ∑ _ : Fin (moveCount (u i) (s i)), ((u i).val.packs+1))
    (B:=fun i => sourceBlock adj (u i) (P i) (M i) (s i) (D i) (a i)) ?_ ?_
  · intro Y Δ f t H
    exact (F.scope t H).test (a:=fun i => a (f i)) (ha.scope t)
  intro Y Δ f t H _
  exact (E.scope t H).source (a:=fun i => a (f i)) adj (N.scope t) (ha.scope t)

end
end BSV2.RAM.GridRun.Job.WideJob
