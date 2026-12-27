import BSV2.RAMMainLoopInv

/-! All frequency groups in one uniform program with the loop count,
panel fills, calls and kernel times charged. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}


noncomputable section

def freqTime (x : Job p d b) := x.packet*(x.panelSize+x.kernelTime+1)

variable {A B : ∀ x, (f x).Band}

theorem frequencies (t : Live (frame p d b) Γ f)
    (hs : ∀ x, (f x).Records (A x) (B x) (Γ.mem x)) :
    Work Γ (fun x => (f x).freqTime) (fun x w =>
      Keeps (block (f x).n 13) (f x).workspace (Γ.mem x) w ∧
      Switch.Striped (n:=(f x).n) (P:=(f x).P) w (block (f x).n 14)
        ((f x).product (A x) (B x))) := by
  refine (Work.loop (R:=fun x => (f x).panelSize+(f x).kernelTime)
    (I:=fun x => (f x).Done (A x) (B x) (Γ.mem x)) (shape.groups t)
    (fun _ => Done.init ..) ?_).post (fun _ _ hw => ⟨hw.keeps,hw.out⟩)
  intro Y Δ g v i hi hl hu
  let r (y : Y) : (f (g y)).Index := ⟨i y,hl y⟩
  have j y := (hs (g y)).left (hu y).keeps le_rfl
  have c := buildPanel (r:=r) (t.trans v) ((gapAt 13).scope (t.trans v))
    (fun y => (j y).coeffs) hi (fun _ => Recovery.block_mono _ (by decide : 10≤13))
  apply Work.seq (S:=fun y => (f (g y)).kernelTime) c
  intro Z Θ k s H
  have state z := (j (k z)).left (H z).1 le_rfl
  apply (multiply (r:=fun z => r (k z)) ((t.trans v).trans s) (hi.scope s) state
    (fun z => (H z).2)).post
  intro z w hw
  exact Done.next (r (k z)) ((hu (k z)).fill (H z).1) hw.1 hw.2

end

end BSV2.RAM.Main.Job
