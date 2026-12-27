import BSV2.RAMLongProgress
import BSV2.RAMLongPair

/-! One command iterates over all levels. The visits may vary by
layer and are summed, never multiplied by a worst-case dense charge. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}

noncomputable section

def Layers (p d b : ℕ) [Fact p.Prime] (a : ℕ → ℕ) (N : ℕ)
    (T : ℕ → ℕ → ℕ) (rev : Bool) (i : ℕ) :=
  ∀ ⦃X : Type⦄ ⦃Γ : Frame X⦄ ⦃f : X → Job p d b⦄, Live (frame p d b) Γ f →
    (∀ z, Allowed a N (f z)) → ∀ ⦃j : X → ℕ⦄, Frozen Γ j →
    (∀ z, j z < H (f z).n+3) → (∀ z, Region (f z).n 10 (f z).m (Γ.mem z)) →
    ∀ ⦃A : ∀ z, (f z).StripeRow⦄,
    (∀ z, (f z).LayerStored (Γ.mem z) i (j z) (A z)) →
      Work Γ (fun z => T (f z).n (j z)) (fun z w =>
        (f z).Changed i (j z) (Γ.mem z) w ∧
        (f z).LayerStored w i (j z) ((f z).applyRow rev (j z) (A z)))

def layerTime (T : ℕ → ℕ → ℕ) (n : ℕ) :=
  ∑ j ∈ range (H n+3), (T n j+1)

variable {a : ℕ → ℕ} {N i : ℕ} {rev : Bool} {T : ℕ → ℕ → ℕ}
  {A : ∀ z, (f z).Rows}

theorem Layers.loop (h : Layers p d b a N T rev i) (hi : 10 ≤ i) (hi' : i<13)
    (t : Live (frame p d b) Γ f) (ha : ∀ z, Allowed a N (f z))
    (hs : ∀ z, Region (f z).n 10 (f z).m (Γ.mem z))
    (hv : ∀ z, RowMem.Stored (Γ.mem z) (block (f z).n i) (A z)) :
    Work Γ (fun z => layerTime T (f z).n) (fun z w =>
      (f z).Stay i (Γ.mem z) w ∧ RowMem.Stored w (block (f z).n i) ((f z).pass rev (A z))) := by
  refine (Work.walk (I:=fun z => (f z).Progress rev i (A z) (Γ.mem z))
    (U:=fun z => T (f z).n) ((shape.height t).add (.const 3))
    (fun z => initial_progress (x:=f z) rev (hv z)) ?_).post (fun _ _ hw => ⟨hw.stable,hw.out⟩)
  intro Y Δ g l j hj hl H
  have u := h (t.trans l) (fun y => ha (g y)) hj hl
    (fun y => (hs _).next (H y).stable.region hi)
    (A:=fun y => (f (g y)).slice (A (g y)) ⟨j y,hl y⟩)
    (fun y => (H y).later ⟨_,hl y⟩ le_rfl)
  exact u.post fun y _ hu => (H y).next hi' (hl y) hu.1 hu.2

end

end BSV2.RAM.Main.Job
