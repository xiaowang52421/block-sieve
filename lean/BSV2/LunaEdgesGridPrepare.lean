import BSV2.LunaEdgesGridParams

/-! Prepare any requested interval of the synchronized tape in the chosen board. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit Gen
open Polynomial AdjoinRoot
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section

variable {p d : ℕ} {b : Family p d} [Fact (1<p^(d+1))]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {loc lo hi ref : X → ℕ}

def Segment (z : WideJob p d b) (a c r loc : ℕ) (w : Mem) :=
  ∀ N k, BareSeed (ambient z) ((engine p d b).keys z) ((engine p d b).reference z r)
    ((engine p d b).slice z a c)
    (board loc (axes z) (strideAt z) N (rankAt z) (2*clockAt z) k)
    (strideAt z) (clockAt z) w

theorem prepare_segment (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hl : Quick Γ loc) (ha : Frozen Γ lo) (hc : Frozen Γ hi) (hr : Frozen Γ ref)
    (hv : ∀ y, ref y < clockAt (u y)) :
    ∃ k, Work Γ (fun y => limit (u y).val.n^k) (fun y w =>
      Keeps (loc y) (limit (u y).val.n^k) (Γ.mem y) w ∧
        Segment (u y) (lo y) (hi y) (ref y) (loc y) w) := by
  let L := (warm p d b).view t
  have e := liftTo (u:=u) t hl.wide
  have q := ((engine p d b).visible.scope e).prepare
    ((stride_calc p d b).scope e) (e.short (stride_short p d b))
    (fun y i => (u y).val.size.arity i)
    ((clock_calc p d b).scope e) (e.short (clock_short p d b))
    (L.read hl.wide ha).calc (L.read hl.wide hc).calc (L.read hl.wide hr).calc hv
  exact L.execute hl q

end
end BSV2.RAM.GridRun.Job.WideJob


