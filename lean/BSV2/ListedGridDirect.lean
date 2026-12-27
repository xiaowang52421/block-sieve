import BSV2.ListedGridParams

/-! A pointwise version of the two-parameter rule so the kernel need not normalize the sizes of generated tables while checking function composition. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

variable {i j : A → ℕ} {p : A → ℕ → Mem → Prop}

theorem Writer.direct (hv : ∀ x, 1≤R x) (ci : Calc Γ i) (cj : Calc Γ j)
    (act : ∀ {Y : Type} {Δ : Scope Y} {f : Y → A}, Link Γ Δ f →
      Read Δ (fun y => i (f y)) → Read Δ (fun y => j (f y)) → ∀ {s : Y → ℕ}, Read Δ s →
        (∀ y, Δ.free y≤s y) →
        Task Δ.toFrame (fun y => R (f y)) (fun y w => Kept (Δ.mem y) (s y) w ∧
          Saved (s y+M (f y)) (p (f y) (s y)) w)) :
    Writer Γ R M p := by
  refine Writer.two hv ci cj ?_
  intro Y Δ f u ri rj s hs he
  exact act u ri rj hs he

end BSV2.RAM.Gen.ListedGrid
