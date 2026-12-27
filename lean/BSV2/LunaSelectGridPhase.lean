import BSV2.LunaSelectGridEnumCore

/-! A phase freezes the reference tick and the candidate range on the running
   frame. Queries are compiled on the opened warm frame. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit BSV2.RAM.Gen BSV2.SparseCount
variable {p d : ℕ} {b : Family p d}
  {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {g : Y → X}
  {u : X → WideJob p d b} {r s loc : X → ℕ}
  {a : ∀ i, Fin (points (u i))} {w : ∀ i, Fin (moveCount (u i) (s i))}
noncomputable section

structure Phase (Γ : Frame X) (u : X → WideJob p d b) (r s : X → ℕ) where
  live : Live (frame p d b) Γ (fun i => (u i).val)
  ref : Frozen Γ r
  tick : ∀ i, r i < clockAt (u i)
  beta : Frozen Γ s
  small : ∀ i, s i ≤ H (u i).val.n
  count : Frozen Γ (fun i => moveCount (u i) (s i))

def Phase.scope (L : Phase Γ u r s) (v : Live Γ Δ g) :
    Phase Δ (fun i => u (g i)) (fun i => r (g i)) (fun i => s (g i)) :=
  ⟨L.live.trans v,L.ref.scope v,fun _ => L.tick _,L.beta.scope v,fun _ => L.small _,L.count.scope v⟩

structure Query (Ξ : Scope X) (u : X → WideJob p d b) (r s : X → ℕ)
    (a : ∀ i, Fin (points (u i))) (w : ∀ i, Fin (moveCount (u i) (s i))) : Type where
  link : Link (wideEnv p d b) Ξ u
  ref : Calc Ξ r
  tick : ∀ i, r i < clockAt (u i)
  beta : Calc Ξ s
  small : Short Ξ.toFrame s
  width : Wide Ξ.toFrame (fun i => moveCount (u i) (s i))
  points : Wide Ξ.toFrame (fun i => WideJob.points (u i))
  address : Calc Ξ (fun i => (a i).val)
  digit : Calc Ξ (fun i => (w i).val)

def Phase.query (L : Phase Γ u r s) (hl : Wide Γ loc)
    (ha : Frozen Γ (fun i => (a i).val)) (hw : Frozen Γ (fun i => (w i).val)) :
    Query (((warm p d b).view L.live).openAt hl) u r s a w := by
  let V := (warm p d b).view L.live
  let e := liftTo L.live hl
  have sh : Short (wideEnv p d b).toFrame (fun z => H z.val.n) :=
    (Bound.identity (wideEnv p d b).toFrame.control).mono (fun z => limit_height z.val.n)
  exact ⟨e,(V.read hl L.ref).calc,L.tick,(V.read hl L.beta).calc,
    (e.short sh).mono L.small,(V.read hl L.count).calc.wide,
    (V.read hl ((Job.shape b).cols.scope L.live)).calc.wide,
    (V.read hl ha).calc,(V.read hl hw).calc⟩

def Resolves (u : X → WideJob p d b) (P : ∀ i, AxisPlan (u i)) (M : ∀ i, MapAt (u i))
    (r s : X → ℕ) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃Ξ : Scope Y⦄ ⦃f : Y → X⦄
    ⦃a : ∀ i, Fin (points (u (f i)))⦄ ⦃w : ∀ i, Fin (moveCount (u (f i)) (s (f i)))⦄,
    Query Ξ (fun i => u (f i)) (fun i => r (f i)) (fun i => s (f i)) a w →
      Atlas.NormalAnswer Ξ (fun i => (u (f i)).val.P.keys) (fun i => P (f i)) (fun i => M (f i))
        (fun i => s (f i)) a w

theorem Phase.enumerate {P : ∀ i, AxisPlan (u i)} {M : ∀ i, MapAt (u i)}
    (L : Phase Γ u r s) (A : Resolves u P M r s) : Enumeration Γ u P M s := by
  refine ⟨L.count,?_,?_,?_⟩
  · intro Y Δ f t a w ha hw
    refine Generated.of_calc (L.live.trans t) ?_
    intro Z Θ g v loc hl
    have q := (L.scope (t.trans v)).query (a:=fun i => a (g i)) (w:=fun i => w (g i))
      hl.wide (ha.scope v) (hw.scope v)
    exact (A (f:=f ∘ g) q).test
  · intro Y Δ f t a w ha hw ok
    refine Generated.of_calc (L.live.trans t) ?_
    intro Z Θ g v loc hl
    have q := (L.scope (t.trans v)).query (a:=fun i => a (g i)) (w:=fun i => w (g i))
      hl.wide (ha.scope v) (hw.scope v)
    exact (A (f:=f ∘ g) q).dest
  intro Y Δ f t a w ha hw ok Z Θ g v j k hj hk
  refine Generated.of_calc ((L.live.trans t).trans v) ?_
  intro W Λ h l loc hl
  let V := (warm p d b).view (((L.live.trans t).trans v).trans l)
  have q := (L.scope (t.trans (v.trans l))).query (a:=fun i => a (g (h i)))
    (w:=fun i => w (g (h i))) hl.wide (ha.scope (v.trans l)) (hw.scope (v.trans l))
  exact (A (f:=f ∘ g ∘ h) q).coefficient (fun i => ok (g (h i)))
    (fun i => j (h i)) (fun i => k (h i)) (V.read hl.wide (hj.scope l)).calc
    (V.read hl.wide (hk.scope l)).calc

end
end BSV2.RAM.GridRun.Job.WideJob
