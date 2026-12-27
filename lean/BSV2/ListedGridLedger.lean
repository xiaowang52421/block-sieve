import BSV2.ListedGridParams
import BSV2.LunaSelectVDenseLedgerTask

/-! A full matching ledger is built from one visible tick without scanning the original, unselected grid. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

open Grid

theorem denseLen_calc (cg : Calc Γ g) (cf : Calc Γ F) (cv : Calc Γ R) :
    Calc Γ (fun x => denseLen (g x) (F x) (R x)) := by
  have h : Calc Γ (fun x => DenseLedger.capacity (g x) (F x) (R x)) :=
    ((((((Calc.const 4).mul cg).add ((Calc.const 3).mul (cg.mul cf))).add cf).add
      ((Calc.const 10).mul cv)).add (.const 6)).congr
        (fun _ => (DenseLedger.capacity_eq ..).symm)
  exact (cg.add (cg.mul cf)).add h

theorem ledger_writer [∀ x i, DecidableEq (J x i)] (v : h.Visible E n P)
    (ck : Calc Γ k) (hk : ∀ x, k x<n x)
    (cf : Calc Γ F) (sf : Short Γ.toFrame F) (hf : ∀ x i, Fintype.card (J x i) ≤ F x)
    (hv : ∀ x, 0<total (J x)) (cv : Calc Γ (fun x => total (J x))) :
    Writer Γ (fun x => total (J x)) (fun x => denseLen (g x) (F x) (total (J x)))
      (fun x a w => Ledger (Layout.full (U x) (Clock.pairs (fun i => (P x i (k x)).combine)))
        w (densePos a (g x) (F x) (total (J x)))) := by
  refine Writer.three hv h.count cv cf ?_
  intro Y Δ f r rg rv rf s hs he
  exact (v.scope r).ledgerTask rg rv rf hs (r.short sf) (fun y => hf (f y))
    (fun y => hv (f y)) he (ck.scope r) (fun y => hk (f y))

end BSV2.RAM.Gen.ListedGrid
