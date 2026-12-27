import BSV2.LunaEdgesGridSheetEntry
import BSV2.LunaReachDecode

/-! The score test uses the same visible clock and address chart as the runner. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit Gen Finset
open SparseCount (assigned validScales mem_validScales validScale_length active)
noncomputable section

variable {p d : ℕ} {b : Family p d}
variable {X Y : Type} {Ξ : Scope X} {Θ : Scope Y} {g : Y → X}
variable {u : X → WideJob p d b} {q : X → Request} {s l : X → ℕ}
  {R : ∀ y, Fin (points (u y))}

structure Survey (Ξ : Scope X) (u : X → WideJob p d b) (q : X → Request)
    (s l : X → ℕ) where
  link : Link (wideEnv p d b) Ξ u
  clock : Calc Ξ (fun y => (q y).ref)
  before : ∀ y, (q y).ref < clockAt (u y)
  neg : Calc Ξ (fun y => (q y).neg.toNat)
  scale : Calc Ξ l
  bound : Calc Ξ s
  small : Short Ξ.toFrame s
  spec : ∀ y, AtScale (u y) (q y) (s y) (l y)

namespace Survey

def scope (h : Survey Ξ u q s l) (t : Link Ξ Θ g) :
    Survey Θ (fun y => u (g y)) (fun y => q (g y)) (fun y => s (g y)) (fun y => l (g y)) :=
  ⟨h.link.trans t,h.clock.scope t,fun _ => h.before _,h.neg.scope t,h.scale.scope t,
    h.bound.scope t,t.short h.small,fun _ => h.spec _⟩

theorem grid (h : Survey Ξ u q s l) : Curve.Ready Ξ (fun y => axes (u y)) :=
  ⟨((engine p d b).atlas.count).scope h.link,h.link.short (engine p d b).atlas.short⟩

theorem width (h : Survey Ξ u q s l) : Calc Ξ (fun y => (q y).width) :=
  (h.scale.dyadic h.grid.small (fun y => validScale_length (h.spec y).valid)).congr
    fun y => (h.spec y).width.symm

theorem bands_count (h : Survey Ξ u q s l) : Curve.Ready Ξ (fun y => samples (u y) (q y)) :=
  ⟨h.grid.count.quot h.width (fun y => (h.spec y).width_pos),
    h.grid.small.mono fun _ => Nat.div_le_self ..⟩

theorem grid_scale (p d : ℕ) (b : Family p d) :
    Calc (wideEnv p d b) (fun z => ell z.val.n) := by
  have hs : Short (wideEnv p d b).toFrame (fun z => ell z.val.n) :=
    (Bound.identity (wideEnv p d b).control).mono fun z =>
      (Nat.lt_two_pow_self.le).trans
        (Nat.pow_le_pow_right (by decide : 0<2) (ell_linear _ (by decide : 1≤3)))
  exact (Read.reg 9 (hs.larger (wideEnv p d b).le) (fun _ => rfl)).calc

theorem group_size (h : Survey Ξ u q s l) :
    Curve.Ready Ξ (fun y => blockCount (u y) (q y) (s y)) :=
  ⟨((grid_scale p d b).scope h.link).multiplicity
      h.bound h.small h.width (fun _ => ell_pos _) (fun y => (h.spec y).width_pos),
    h.bands_count.small.mono fun y => (h.spec y).count⟩
theorem extension [Fact p.Prime] (h : Survey Ξ u q s l) :
    Curve.Ready Ξ (fun y => aux (u y) (q y)) := h.bands_count.rank_size p d

theorem marks (h : Survey Ξ u q s l) (c : Calc Ξ (fun y => (R y).val)) :
    Marks Ξ (fun y => axes (u y))
      (fun y => SparseCount.axisValue (scores (u y) (q y)) (access (u y) (R y))) := by
  have v := ((engine p d b).visible.scope h.link).pairing h.clock h.before
  have w : Wide (wideEnv p d b).toFrame (fun z => points z) :=
    (((Bound.identity (wideEnv p d b).words).raised b.C).mono
      (fun z => z.val.size.extent))
  have hw : Wide Ξ.toFrame
      (fun y => Fintype.card (SparseCount.Address ((engine p d b).grid (u y)))) :=
    (h.link.wide w).congr (fun y => ((engine p d b).total (u y)).symm)
  exact v.marks (((engine p d b).atlas.scope h.link).pointDecode R c hw) h.neg

theorem assigned_test (h : Survey Ξ u q s l) (c : Calc Ξ (fun y => (R y).val)) :
    Detect Ξ (fun y => access (u y) (R y) ∈ rowsAt (u y) (q y) (s y) (l y)) :=
  (h.marks (R:=R) c).assigned_row
    (m:=fun y => axes (u y)) (l:=fun y => ell (u y).val.n)
    ((grid_scale p d b).scope h.link) h.bound h.small
    (fun _ => ell_pos _) h.scale (fun y => (h.spec y).valid)

end Survey
end
end BSV2.RAM.GridRun.Job.WideJob

