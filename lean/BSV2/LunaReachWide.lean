import BSV2.LunaReachDecode
import BSV2.RAMWarmBridge

/-! The inverse mixed-radix map for a live wide job. -/
namespace BSV2.RAM.Main.Job.WideJob
open BSV2.RAM.Gen Appendix.Gen.Emit SparseCount
variable {p d b : ℕ} [Fact p.Prime] {X : Type} {Γ : Scope X}
  {u : X → WideJob p d b}

theorem pointDecode (link : Link (wideEnv p d b) Γ u)
    (i : ∀ x, Fin (points (u x))) (ci : Calc Γ (fun x => (i x).val)) :
    (((engine p d b).atlas.scope link)).Point (fun x => (code (u x)).symm (i x)) := by
  have hc : Calc (wideEnv p d b) (fun z => z.val.P.N) := settings.period
  have hw : Wide Γ.toFrame
      (fun x => Fintype.card (Address ((engine p d b).grid (u x)))) :=
    ((hc.scope link).wide).congr fun x => ((engine p d b).total (u x)).symm
  exact (((engine p d b).atlas.scope link)).pointDecode i ci hw

end BSV2.RAM.Main.Job.WideJob

