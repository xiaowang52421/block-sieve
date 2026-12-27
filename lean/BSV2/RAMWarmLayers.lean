import BSV2.RAMWarmRate

/-! Build the same program for every admissible coefficient row and either
Fourier direction. This step only asserts the dense cost. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}

variable {F : Provider (p^(d+1))} {c h : ℕ} {rev : Bool} {i : ℕ}
variable {α : ℕ → ℕ}

theorem layers (b : ℕ) (v : F.Valid) (h : ℕ) (α : ℕ → ℕ) :
    ∃ B, ∀ rev i, i<13 → MaskedLayers p d b α B (rate F h α) rev i := by
  let : Fact (1<p^(d+1)) := ⟨Job.two p d⟩
  obtain ⟨c,B,hB⟩ := threshold b v h
  refine ⟨B,?_⟩
  intro rev i hi X Γ f t hf j hj he _ hm A hd
  have fits y := hB (f y) (hf y).2
  let z (y : X) : WideJob p d b := ⟨f y,(fits y).choose⟩
  have q := dense (u:=z) (A:=A) t hi hj he (fun y => (fits y).choose_spec) hm hd
  exact q.mono fun y => (price_eq F h (z y) (hf y).1 (j y)).le

theorem dense_layers (b : ℕ) (v : F.Valid) (h : ℕ) (α : ℕ → ℕ) :
    ∃ B, ∀ rev i, i<13 → Layers p d b α B
      (fun n j => maskCost p α n j + rate F h α n j) rev i := by
  obtain ⟨B,hB⟩ := layers b v h α
  exact ⟨B,fun rev i hi => (hB rev i hi).toLayers hi⟩

end WideJob
end

end BSV2.RAM.Main.Job
