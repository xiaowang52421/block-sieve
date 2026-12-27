import BSV2.ListedGridBind
import BSV2.LunaRateVDenseBank

/-! Read a bounded number of runtime parameters into persistent registers. The number of addresses itself need only fit a word. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

variable {a i j : A → ℕ} {p : A → ℕ → Mem → Prop}

theorem Writer.two (hv : ∀ x, 1≤R x) (ci : Calc Γ i) (cj : Calc Γ j)
    (act : ∀ {Y : Type} {Δ : Scope Y} {f : Y → A}, Link Γ Δ f →
      Read Δ (i ∘ f) → Read Δ (j ∘ f) → ∀ {s : Y → ℕ}, Read Δ s →
        (∀ y, Δ.free y≤s y) → Writes Δ (R ∘ f) s (M ∘ f) (p ∘ f)) :
    Writer Γ R M p := by
  refine Writer.bind hv ci ?_
  intro Y Δ f u ri
  refine Writer.bind (fun y => hv (f y)) (cj.scope u) ?_
  intro Z Θ g r rj W Ω d q s hs he
  exact act (u.trans (r.trans q)) (ri.scope (r.trans q)) (rj.scope q) hs he

theorem Writer.three (hv : ∀ x, 1≤R x) (ca : Calc Γ a) (ci : Calc Γ i) (cj : Calc Γ j)
    (act : ∀ {Y : Type} {Δ : Scope Y} {f : Y → A}, Link Γ Δ f →
      Read Δ (a ∘ f) → Read Δ (i ∘ f) → Read Δ (j ∘ f) → ∀ {s : Y → ℕ}, Read Δ s →
        (∀ y, Δ.free y≤s y) → Writes Δ (R ∘ f) s (M ∘ f) (p ∘ f)) :
    Writer Γ R M p := by
  refine Writer.bind hv ca ?_
  intro Y Δ f u ra
  refine Writer.two (fun y => hv (f y)) (ci.scope u) (cj.scope u) ?_
  intro Z Θ g r ri rj s hs he
  exact act (u.trans r) (ra.scope r) ri rj hs he

open Bank
theorem bank_writer [NeZero b] {α : ℝ} (W : UniformShear b α)
    (cv : Calc Γ R) (hv : ∀ x, 0<R x) (cg : Calc Γ g) (sg : Short Γ.toFrame g) :
    Writer Γ R (fun x => W.bankWords (denseK (g x) (R x)))
      (fun x a => W.Pages a (denseK (g x) (R x))) := by
  intro Y Δ f u s hs he
  exact dense_fill_task W hs he (cv.scope u) (fun y => hv (f y)) (cg.scope u) (u.short sg)

end BSV2.RAM.Gen.ListedGrid
