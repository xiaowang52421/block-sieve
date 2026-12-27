import BSV2.LunaSelectGridPhase
import BSV2.RAMScaledBranch

/-! Compile the two concrete instructions of a visible grid and branch on the
   actual instruction index. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit BSV2.RAM.Gen
open scoped Classical
variable {p d : ℕ} {b : Family p d} [Fact (1 < p^(d+1))]
  {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {g : Y → X}
  {u : X → WideJob p d b} {r s j : X → ℕ}
noncomputable section

def scheduled (Γ : Frame X) (u : X → WideJob p d b) (j s : X → ℕ)
    (ok : ∀ i, j i < (sectionProgram (u i)).length) :=
  Enumeration Γ u (fun i => (sectionStep (u i) (j i) (ok i)).plan)
    (fun i => (sectionStep (u i) (j i) (ok i)).act) s

theorem Phase.even (L : Phase Γ u r s) :
    scheduled Γ u (fun i => 2*r i) s
      (fun i => by rw [sectionProgram_length]; have := L.tick i; omega) := by
  apply L.enumerate
  intro Y Ξ f a w Q
  exact sectionEvenAnswer Q.link Q.address Q.points Q.ref Q.tick Q.digit

theorem Phase.odd (L : Phase Γ u r s) :
    scheduled Γ u (fun i => 2*r i+1) s
      (fun i => by rw [sectionProgram_length]; have := L.tick i; omega) := by
  apply L.enumerate
  intro Y Ξ f a w Q
  exact sectionOddAnswer Q.link Q.address Q.points Q.ref Q.tick Q.beta Q.small Q.width Q.digit

omit [Fact (1 < p^(d+1))] in
theorem Enumeration.congr {P P' : ∀ i, AxisPlan (u i)} {M M' : ∀ i, MapAt (u i)}
    (h : Enumeration Γ u P M s) (hp : ∀ i, P i = P' i) (hm : ∀ i, M i = M' i) :
    Enumeration Γ u P' M' s :=
  (funext hp : P=P') ▸ (funext hm : M=M') ▸ h

structure Round (Γ : Frame X) (u : X → WideJob p d b) (j s : X → ℕ) where
  phase : Phase Γ u (fun i => j i / 2) s
  step : Frozen Γ j
  valid : ∀ i, j i < (sectionProgram (u i)).length

def Round.scope (L : Round Γ u j s) (v : Live Γ Δ g) :
    Round Δ (fun i => u (g i)) (fun i => j (g i)) (fun i => s (g i)) :=
  ⟨L.phase.scope v,L.step.scope v,fun _ => L.valid _⟩

def makeRound (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hj : Frozen Γ j) (hi : ∀ i, j i < (sectionProgram (u i)).length)
    (hs : Frozen Γ s) (small : ∀ i, s i ≤ H (u i).val.n)
    (hw : Frozen Γ (fun i => moveCount (u i) (s i))) : Round Γ u j s := by
  refine ⟨⟨t,fun _ _ _ v => (hj v).div (.const 2),?_,hs,small,hw⟩,hj,hi⟩
  intro i
  have h := hi i
  rw [sectionProgram_length] at h
  omega

theorem Phase.on_even (L : Phase Γ u r s)
    (ok : ∀ i, j i < (sectionProgram (u i)).length) (eq : j = fun i => 2*r i) :
    scheduled Γ u j s ok := by
  subst j
  exact L.even

theorem Phase.on_odd (L : Phase Γ u r s)
    (ok : ∀ i, j i < (sectionProgram (u i)).length) (eq : j = fun i => 2*r i+1) :
    scheduled Γ u j s ok := by
  subst j
  exact L.odd

theorem Round.even (L : Round Γ u j s) (he : ∀ i, j i % 2 = 0) :
    scheduled Γ u j s L.valid := by
  apply L.phase.on_even
  funext i
  have := he i
  omega

theorem Round.odd (L : Round Γ u j s) (he : ∀ i, ¬j i % 2 = 0) :
    scheduled Γ u j s L.valid := by
  apply L.phase.on_odd
  funext i
  have := he i
  omega

theorem Round.dispatch {Q : X → Mem → Prop} (L : Round Γ u j s)
    (go : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, View Γ Δ f →
      scheduled Δ (fun i => u (f i)) (fun i => j (f i))
        (fun i => s (f i)) (fun i => L.valid (f i)) →
      Scaled Δ (fun i => limit (u (f i)).val.n) (fun i => R (f i)) (fun i => Q (f i))) :
    Scaled Γ (fun i => limit (u i).val.n) R Q := by
  let T i := j i % 2 = 0
  have ht : Test Γ T := (L.step.num.mod (.const 2)).equal (.const 0)
  refine Scaled.branch ht (fun _ => Nat.pow_pos (by decide)) ?_ ?_
  · let v := Γ.restrict (Subtype.val (p:=T))
    exact go v ((L.scope v.live).even fun i => i.property)
  let v := Γ.restrict (Subtype.val (p:=fun i => ¬T i))
  exact go v ((L.scope v.live).odd fun i => i.property)

end
end BSV2.RAM.GridRun.Job.WideJob
