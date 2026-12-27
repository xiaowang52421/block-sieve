import BSV2.ListedGridWriter
import BSV2.LunaMovesVDenseCalc

/-! Calculate a parameter before writing. The cost accounts for the scratch program and the words overwritten while setting up a call. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

variable {p r : A → ℕ → Mem → Prop} {a L : A → ℕ}

theorem Writer.bind (hr : ∀ x, 1≤R x) (ca : Calc Γ a)
    (step : ∀ {Y : Type} {Δ : Scope Y} {f : Y → A}, Link Γ Δ f →
      Read Δ (a ∘ f) → Writer Δ (R ∘ f) (M ∘ f) (p ∘ f)) :
    Writer Γ R M p := by
  intro Y Δ f u s hs he
  refine Task.withCalc (ca.scope u) hs he (fun y => hr (f y)) ?_
  intro Z Θ g v ra rs hh hmem
  have hq := step (u.trans v) ra (Link.refl Θ) rs hh
  exact Task.weaken hq (fun z _ hw =>
    ⟨fun i hi => (hw.1 i hi).trans (hmem z i hi),hw.2⟩)

theorem Writer.append (hp : Writer Γ R M p) (hr : Writer Γ R L r)
    (hv : ∀ x, 1≤R x) (cm : Calc Γ M) :
    Writer Γ R (fun x => M x+L x) (fun x a w => p x a w ∧ r x (a+M x) w) := by
  refine Writer.bind hv cm ?_
  intro Y Δ f u rm Z Θ g v s hs he
  exact Writes.seq (hp (u.trans v) hs he) (hr.scope (u.trans v)) hs he (rm.scope v)

end BSV2.RAM.Gen.ListedGrid
