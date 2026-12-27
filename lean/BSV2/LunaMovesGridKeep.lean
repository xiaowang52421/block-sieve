import BSV2.LunaMovesGridSizes
import BSV2.LunaMovesGridGenerate

/-! Keep the generated header values in live registers for subsequent passes. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit Gen Finset
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {q : X → Request} {s l loc : X → ℕ} {R : X → ℕ} {P : X → Mem → Prop}

theorem use_title (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ha : Quick Γ loc) (hl : Frozen Γ l) (hs : Frozen Γ s)
    (bs : ∀ y, s y ≤ H (u y).val.n) (ht : ∀ y, (q y).ref < clockAt (u y))
    (spec : ∀ y, AtScale (u y) (q y) (s y) (l y))
    (titles : ∀ y, title (u y) (q y) (s y) (loc y) (Γ.mem y))
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, View Γ Δ f →
      Frozen Δ (fun y => loc (f y)) →
      Sizes Δ (fun y => u (f y)) (fun y => q (f y)) (fun y => s (f y)) →
      Work Δ (fun y => R (f y)) (fun y => P (f y))) : Work Γ R P := by
  let D := surveyOf (u:=u) t e ha hl hs bs ht spec
  have hk : Wide Γ (fun y => blockCount (u y) (q y) (s y)) := D.group_size.count.wide
  have hn : Wide Γ (fun y => samples (u y) (q y)) := D.bands_count.count.wide
  have hu : Wide Γ (fun y => aux (u y) (q y)) := D.extension.count.wide
  refine Work.bind ha ?_
  intro Y Δ f v hloc
  have tt (y : Y) : title (u (f y)) (q (f y)) (s (f y)) (loc (f y)) (Δ.mem y) := by
    have h := titles (f y)
    rw [← v.memory y] at h
    exact h
  have ck := hloc.num.read (fun y => (tt y).1) (v.live.wide hk)
  have cn := (hloc.num.add (.const 1)).read (fun y => (tt y).2.1) (v.live.wide hn)
  have cu := ((hloc.num.add (.const 1)).add (.const 1)).read
    (fun y => (tt y).2.2.1) (v.live.wide hu)
  refine Work.bind ck ?_
  intro Z Θ g w hrows
  refine Work.bind (cn.scope w) ?_
  intro W Ψ j a hslots
  refine Work.bind (cu.scope (w.trans a)) ?_
  intro V Ω r c hrank
  exact next (((v.trans w).trans a).trans c) (hloc.scope (((w.trans a).trans c).live))
    ⟨hrows.scope (a.live.trans c.live),hslots.scope c.live,hrank⟩

end
end BSV2.RAM.GridRun.Job.WideJob

