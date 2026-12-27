import BSV2.RAMMainWeights

/-! Load all local weights of one frequency group, with real key
arithmetic and a zero branch for the unused high coefficients. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}

variable {r : ∀ x, (f x).Index} {i : ∀ x, (f x).WideIx}

theorem panelQuery (t : Live (frame p d b) Γ f)
    (ht : ∀ x, (f x).Coeffs (Γ.mem x)) (hr : Quick Γ (fun x => (r x).val))
    (hi : Quick Γ (fun x => (i x).1.val)) (hj : Quick Γ (fun x => (i x).2.val)) :
    PackedQuery Γ (fun x => (f x).panel (r x) (i x)) := by
  have ck := (shape.scope t).key hi
  have h₁ := (((hr.mul (.const 12005)).add ck).mul (shape.rank t))
  have loc := (((address (by decide : 9<14)) t).add h₁).add hj
  apply PackedQuery.casesOn (hi.less ((Quick.const 3).mul (config.length t)))
  · intro Y Δ g p' hc
    apply PackedQuery.read (loc.scope p') ((t.trans p'.live).wide (bitSpace _))
    intro y
    rw [p'.memory y]
    exact (ht _).read _ _ (hc y)
  intro Y Δ g p' hc
  have u := t.trans p'.live
  exact (PackedQuery.blank (shape.lane u) (u.wide (bitSpace _))).congr fun y =>
    (panel_zero _ _ (hc y)).symm

noncomputable def panelSize (x : Job p d b) := 2*(2*x.Q)*x.U

theorem panel_eq (x : Job p d b) : x.panelSize = 4*x.cells := by
  unfold panelSize cells
  ring

theorem buildPanel (t : Live (frame p d b) Γ f) (ha : Frozen Γ a)
    (ht : ∀ x, (f x).Coeffs (Γ.mem x)) (hr : Frozen Γ (fun x => (r x).val))
    (he : ∀ x, block (f x).n 10 ≤ a x) :
    Work Γ (fun x => (f x).panelSize) (fun x w =>
      Keeps (a x) (f x).panelSize (Γ.mem x) w ∧ Freq.Sheet w (a x) ((f x).panel (r x))) := by
  have m := (Quick.const 2).mul ((Quick.const 2).mul (config.length t))
  refine (Work.matrix (V:=fun x j l => (f x).panel (r x) (j,l))
    ha m (shape.rank.scope t) ?_).post ?_
  · intro Y Δ g p' j l cj cl H
    exact panelQuery (r:=fun y => r (g y)) (i:=fun y => (j y,l y)) (t.trans p')
      (fun y => (ht _).left (H y) (he _)) (hr p') cj cl
  intro x w hw
  refine ⟨hw.1,fun j l => ?_⟩
  rw [Nat.add_assoc]
  exact hw.2 j l

end BSV2.RAM.Main.Job
