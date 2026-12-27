import BSV2.ListedGridParams
import BSV2.LunaSectionVDenseBlocks

/-! Sequentially list a short sequence of layers, allowing each layer to have as many words as the full volume times a polynomial in the control bound. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

theorem Writer.blocks (hv : ∀ x, 1≤R x) (cn : Calc Γ n) (sn : Short Γ.toFrame n)
    (cm : Calc Γ M) (p : A → ℕ → ℕ → Mem → Prop)
    (step : ∀ {Y : Type} {Δ : Scope Y} {f : Y → A}, Link Γ Δ f →
      ∀ {i : Y → ℕ}, Calc Δ i → (∀ y, i y<n (f y)) →
        Writer Δ (R ∘ f) (M ∘ f) (fun y => p (f y) (i y))) :
    Writer Γ R (fun x => n x*M x) (fun x a w => ∀ i<n x, p x i (a+i*M x) w) := by
  refine Writer.two hv cn cm ?_
  intro Y Δ f u rn rm s hs he
  have h := RAM.Gen.Task.fillBlocks (P:=fun y => p (f y)) rn.query (u.short sn)
    hs rm he (fun y => hv (f y)) (by
      intro Z Θ g q i ri ra hi hh
      have hh' := step (u.trans q) ri.calc hi (Link.refl Θ) ra hh
      refine Task.weaken hh' ?_
      intro z w hw
      refine ⟨hw.1,fun m hm => hw.2 m ?_⟩
      intro j hj
      apply hm
      dsimp only [Function.comp_apply] at *
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact hj)
  refine Task.weaken h ?_
  intro y w hw
  refine ⟨hw.1,fun m hm i hi => hw.2 i hi m ?_⟩
  intro j hj
  exact hm j (hj.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _))

end BSV2.RAM.Gen.ListedGrid
