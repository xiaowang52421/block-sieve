import BSV2.ListedGridDirect

/-! One pass over all addresses generates the monomial circuit, with neither a lookup oracle nor the expanded multiplication matrices. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

theorem mono_writer [Fact (1<b)] (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (v : h.Visible E n P) (ck : Calc Γ k) (hk : ∀ x, k x<n x)
    (hv : ∀ x, 0<Fintype.card (Address (J x)))
    (vn : Calc Γ (fun x => Fintype.card (Address (J x)))) :
    Writer Γ (fun x => Fintype.card (Address (J x)))
      (fun x => monoWords (Fintype.card (Address (J x))) (Q x).natDegree)
      (fun x => MonoList (E.basis x) (U x) (fun i => P x i (k x))) := by
  refine Writer.direct hv vn (dense_stride E).1 ?_
  intro Y Δ f u rn rm s hs he
  exact mono_ready hl hz (v.scope u) (ck.scope u) (fun y => hk (f y))
    (fun y => hv (f y)) rn hs he rm

end BSV2.RAM.Gen.ListedGrid
