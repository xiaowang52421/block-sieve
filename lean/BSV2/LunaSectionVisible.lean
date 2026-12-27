import BSV2.LunaSectionPerm
import BSV2.LunaReachEntry
import BSV2.LunaSectionSteps

/-! One generated monomial step, with its actual destination and entry. -/
namespace BSV2.RAM.Gen.Atlas
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync BSV2.Tensor BSV2.SparseCount
variable {A : Type} {Γ : Scope A} {m n r : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)] [∀ x i, DecidableEq (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} [Fact (1<b)] {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}
  {h : Atlas Γ U} {Y : ∀ x, Address (I x)}
  {j k : ∀ x, Fin (Q x).natDegree}

theorem Visible.sectionMonoEntry (v : h.Visible E n P) (y : h.Point Y)
    (cr : Calc Γ r) (hr : ∀ x, r x < n x)
    (cj : Calc Γ (fun x => (j x).val)) (ck : Calc Γ (fun x => (k x).val))
    (s : ∀ x, Row.Step (I x) (Q x).natDegree (ZMod b))
    (hs : ∀ x, (s x).plan = Mono.plan (fun i => (P x i (r x)).asMono))
    (ha : ∀ x, (s x).act = (E.basis x).expandMatrix
      (Tensor.product (Mono.axes (fun i => (P x i (r x)).asMono)))) :
    Calc Γ (fun x => ((s x).act ((s x).plan.mono (Y x), j x) (Y x, k x)).val) := by
  have hp := sectionPointOfPlans (h:=h) (Y:=Y)
    (fun x i => (P x i (r x)).asMono) (fun x => (s x).plan) hs (v.monoPoint y cr hr)
  have he : ∀ x, (s x).plan.mono (Y x) =
      (Mono.parallel (fun i => (P x i (r x)).asMono)).perm (Y x) :=
    fun x => congrArg (fun S : Layer (I x) => S.mono (Y x)) (hs x)
  apply (v.parallelEntryCalc hp cr hr cj ck he).congr
  intro x
  rw [ha x]

end BSV2.RAM.Gen.Atlas

