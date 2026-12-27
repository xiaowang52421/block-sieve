import BSV2.LunaScaleGridBlock

/-! Test each candidate before generating its destination and coefficients. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit BSV2.SparseCount
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {src dst loc s : X → ℕ} {D : ∀ i, Plate (u i)}
variable {P : ∀ i, AxisPlan (u i)} {M : ∀ i, MapAt (u i)}
variable {a : ∀ i, Fin (points (u i))} {w : ∀ i, Fin (moveCount (u i) (s i))}

theorem point_wide (t : Live (frame p d b) Γ (fun i => (u i).val))
    (y : ∀ i, AddressAt (u i)) :
    Wide Γ (fun i => (code (u i) (y i)).val) :=
  (point_count (u:=u) t).num.wide.mono fun _ => (Fin.isLt _).le
def contribution (adj : Bool) (z : WideJob p d b) (P : AxisPlan z) (M : MapAt z)
    (β : ℕ) (D : Plate z) (a : Fin (points z)) (w : Fin (moveCount z β)) :=
  if visits z P β a w then
    edgeBlock adj z M D ((code z).symm a) (moved z P β a w) else 0

variable [hp : Fact p.Prime]
theorem EdgeSpace.candidate (E : EdgeSpace Γ u src dst loc D)
    (adj : Bool) (N : Enumeration Γ u P M s)
    (ha : Frozen Γ (fun i => (a i).val)) (hw : Frozen Γ (fun i => (w i).val)) :
    Accrues Γ u dst loc (fun i => (u i).val.packs)
      (fun i => contribution adj (u i) (P i) (M i) (s i) (D i) (a i) (w i)) := by
  let T i := visits (u i) (P i) (s i) (a i) (w i)
  let b i := moved (u i) (P i) (s i) (a i) (w i)
  let K i := edgeBlock adj (u i) (M i) (D i) ((code (u i)).symm (a i)) (b i)
  refine (Accrues.detect (P:=T) (B:=K) (R:=fun i => (u i).val.packs)
    (N.test (.refl Γ) a w ha hw) E.temp E.hi ?_).mono (fun i => by split <;> omega)
  intro Y Δ f t H ok
  have L := E.scope t H
  have gen := N.dest t (fun i => a (f i)) (fun i => w (f i)) (ha.scope t) (hw.scope t) ok
  have m := N.matrix t (fun i => a (f i)) (fun i => w (f i)) (ha.scope t) (hw.scope t) ok
  refine Accrues.bind gen L.temp L.hi (point_wide (u:=fun i => u (f i)) L.live
    (fun i => b (f i))) ?_
  intro Z Θ g r G hb
  exact (L.scope r G).block adj (m.scope r) ((point_frozen (a:=a) ha).scope (t.trans r)) hb

end
end BSV2.RAM.GridRun.Job.WideJob

