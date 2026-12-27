import BSV2.LunaReachMarks
import BSV2.RAMEdgeBind

/-! A generated scalar is kept in a register while the bitmap remains below the workspace. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Finset
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {dst loc R R' a : X → ℕ} {S : ∀ y, Finset (AddressAt (u y))}

theorem flags_above {N d l : ℕ} {S : Finset (Fin N)} {m w : Mem}
    (h : Flags m d S) (hr : Above l m w) (he : d+N ≤ l) : Flags w d S :=
  fun i => (hr.read ((Nat.add_lt_add_left i.isLt d).trans_le he)).trans (h i)

theorem MarksSet.bind (gen : Generated Γ u a) (hl : Frozen Γ loc)
    (hd : ∀ y, dst y + points (u y) ≤ loc y) (ha : Wide Γ a)
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Commit (loc (f y)) (dst (f y)) (points (u (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      Frozen Δ (fun y => a (f y)) →
      MarksSet Δ (fun y => u (f y)) (fun y => dst (f y)) (fun y => loc (f y))
        (fun y => R (f y)) (fun y => S (f y))) :
    MarksSet Γ u dst loc R S := by
  intro Y Δ f t A H
  refine (gen.scope t).bind (hl.scope t) (t.wide ha) ?_
  intro Z Θ g r G read
  have K := next (t.trans r) (fun y => (H (g y)).1.trans (.of_above (G y))) read
  have s := K (.refl _) (fun y => A (g y))
    (fun y => ⟨Commit.refl _ _ _ _,flags_above (H (g y)).2 (G y) (hd _)⟩)
  exact s.post fun y _ hw => ⟨(Commit.of_above (G y)).trans hw.1,hw.2⟩

theorem MarksSet.cost (k c : ℕ) (h : MarksSet Γ u dst loc R S)
    (he : ∀ y, R y+1 ≤ c*((R' y+1)*limit (u y).val.n^k)) : MarksSet Γ u dst loc R' S :=
  fun _ _ _ t A H => (h t A H).cost (c:=c) (k:=k) (fun _ => he _)

end
end BSV2.RAM.Main.Job.WideJob
