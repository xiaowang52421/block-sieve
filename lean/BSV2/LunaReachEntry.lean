import BSV2.LunaReachMono
import BSV2.GenSeriesInverse
import BSV2.GenTickRaw

/-! Matrix entries of a generated monomial layer in the shared power basis. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit SparseCount Sync
variable {A : Type} {Γ : Scope A} {m n r : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)] [∀ x i, DecidableEq (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} [Fact (1<b)] {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}
  {h : Atlas Γ U} {X Y : ∀ x, Address (I x)}
  {j k : ∀ x, Fin (Q x).natDegree}

namespace Atlas

theorem Visible.parallelEntry (v : h.Visible E n P) (y : h.Point Y)
    (cr : Calc Γ r) (hr : ∀ x, r x < n x)
    (cj : Calc Γ (fun x => (j x).val)) (ck : Calc Γ (fun x => (k x).val))
    (hyx : ∀ x, Y x = (Tensor.Mono.parallel (fun i => (P x i (r x)).asMono)).perm (X x)) :
    Residue Γ (fun x => (E.basis x).expandMatrix
      (Tensor.product (Tensor.Mono.axes (fun i => (P x i (r x)).asMono)))
      (Y x,j x) (X x,k x)) := by
  apply ((v.parallelScale y cr hr).rho cj ck).congr
  intro x
  change (E.basis x).rho
    ((Tensor.Mono.parallel (fun i => (P x i (r x)).asMono)).scale (Y x)) (j x) (k x) =
    (E.basis x).rho
      (Tensor.product (Tensor.Mono.axes (fun i => (P x i (r x)).asMono)) (Y x) (X x))
      (j x) (k x)
  rw [Tensor.Mono.parallel_op,Tensor.Mono.op,Matrix.of_apply,ite_eq_left (hyx x).symm]

theorem Visible.parallelEntryCalc (v : h.Visible E n P) (y : h.Point Y)
    (cr : Calc Γ r) (hr : ∀ x, r x < n x)
    (cj : Calc Γ (fun x => (j x).val)) (ck : Calc Γ (fun x => (k x).val))
    (hyx : ∀ x, Y x = (Tensor.Mono.parallel (fun i => (P x i (r x)).asMono)).perm (X x)) :
    Calc Γ (fun x => ((E.basis x).expandMatrix
      (Tensor.product (Tensor.Mono.axes (fun i => (P x i (r x)).asMono)))
      (Y x,j x) (X x,k x)).val) :=
  (v.parallelEntry y cr hr cj ck hyx).val

end Atlas
end BSV2.RAM.Gen


