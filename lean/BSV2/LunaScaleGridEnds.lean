import BSV2.LunaScaleGridPair
import BSV2.GridRunMeter

/-! Start and finish the forward section with metered buffer operations. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {F : Kernel (p^(d+1))} {c : ℕ} {j : X → ℕ}
theorem Meter.startForward (M : Meter Γ u F c j) (D : ∀ y, Plate (u y)) :
    Transition Γ u false j (fun y => seedBuffer (u y) (D y))
      (fun y => forwardBank (u y) (j y) (D y) 0) (fun y => pieceFee F (u y) (j y)) := by
  have z : Transition Γ u false j (fun y => seedBuffer (u y) (D y))
      (fun y => putAt (seedBuffer (u y) (D y)) 1 0) (fun y => pieceFee F (u y) (j y)) :=
    M.zero (k:=1) (by decide)
  have hd : ∀ y, putAt (seedBuffer (u y) (D y)) 1 0 0 = some (D y) := by
    intro y
    simp [putAt,seedBuffer]
  have q := M.copy (rev:=false) (a:=0) (k:=2) (by decide) (by decide) (by decide) hd
  have e : (fun y => putAt (putAt (seedBuffer (u y) (D y)) 1 0) 2 (D y)) =
      (fun y => forwardBank (u y) (j y) (D y) 0) := by
    funext y
    rfl
  simpa only [e] using z.chain q

theorem Meter.endForward (M : Meter Γ u F c j) (D : ∀ y, Plate (u y))
    (hD : ∀ y, inputReady (u y) false (D y)) :
    Transition Γ u false j
      (fun y => forwardBank (u y) (j y) (D y) (2*clockAt (u y)))
      (fun y => putAt (emptyAt (u y)) 1 (fullImage (u y) false (D y)))
      (fun y => pieceFee F (u y) (j y)) := by
  have hd : ∀ y, forwardBank (u y) (j y) (D y) (2*clockAt (u y)) 2 =
      some ((forwardPair (u y) (j y) (D y) (2*clockAt (u y))).2) := by
    intro y
    simp [forwardBank,frontBank,putAt]
  have ha : ∀ y, forwardBank (u y) (j y) (D y) (2*clockAt (u y)) 1 =
      some ((forwardPair (u y) (j y) (D y) (2*clockAt (u y))).1) := by
    intro y
    simp [forwardBank,frontBank,putAt]
  have eq : ∀ y, (forwardPair (u y) (j y) (D y) (2*clockAt (u y))).1 +
      (forwardPair (u y) (j y) (D y) (2*clockAt (u y))).2 = fullImage (u y) false (D y) :=
    fun y => forwardPair_finish (u y) (j y) (D y) (hD y)
  have q := M.add (rev:=false) (a:=2) (k:=1) (by decide) (by decide) (by decide) hd ha
  refine q.weaken ?_
  intro y k _ E hE
  by_cases hk : k=1
  · subst k
    simp only [putAt, ↓reduceIte, Option.some.injEq] at hE
    subst E
    simp only [putAt, ↓reduceIte]
    rw [eq y]
  · simp only [putAt, hk, ↓reduceIte, emptyAt, reduceCtorEq] at hE

end
end BSV2.RAM.GridRun.Job.WideJob

