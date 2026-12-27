import BSV2.LunaMovesGridHeaderKeep
import BSV2.LunaEdgesGridSheetCompile

/-! Generate the size header and all three geometric coefficient arrays. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit Gen Finset
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {q : X → Request} {s l loc : X → ℕ}

theorem compile_title (h : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ha : Quick Γ loc) (hl : Frozen Γ l) (hs : Frozen Γ s)
    (bs : ∀ y, s y ≤ H (u y).val.n) (ht : ∀ y, (q y).ref < clockAt (u y))
    (spec : ∀ y, AtScale (u y) (q y) (s y) (l y)) :
    Work Γ (fun y => (u y).val.cold h) (fun y w =>
      Above (loc y) (Γ.mem y) w ∧ title (u y) (q y) (s y) (loc y) w) := by
  let D := surveyOf (u:=u) t e ha hl hs bs ht spec
  have k := Strip.one D.group_size.count
  have r := Strip.one D.bands_count.count
  have a := Strip.one D.extension.count
  have T := k.append (r.append (a.append (D.bands_count.bank p d)))
  obtain ⟨m,Hm⟩ := ((warm p d b).view t).execute ha T.output
  refine charge_setup (f:=fun y => (u y).val) h m
    (Hm.post fun _ _ h' => ⟨⟨_,h'.1⟩,h'.2⟩) ?_
  intro y
  exact (Nat.le_mul_of_pos_left _ (u y).property).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0<3))

end
end BSV2.RAM.GridRun.Job.WideJob

