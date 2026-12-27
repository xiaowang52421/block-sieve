import BSV2.GenGroupOrdinal

/-! Evaluate a product in increasing key order, with each intermediate
value bounded by the final positive product. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}

namespace Bundle

theorem product (D : Book Γ I) (M : ∀ x, Moduli (I x) (N x))
    (s : Short Γ.toFrame N)
    (h : ∀ ⦃C : Type⦄ ⦃Θ : Scope C⦄ ⦃g : C → A⦄, ∀ t : Link Γ Θ g,
      ∀ ⦃i : ∀ y, I (g y)⦄, (D.scope t).Known i →
        Calc Θ (fun y => (M (g y)).q (i y))) : Calc Γ N := by
  let T x j := ∏ i ∈ D.beforeKey x j, (M x).q i
  have ht : Calc Γ (fun x => T x (D.size x)) := by
    apply D.count.loop (F:=T) D.short (s.larger Γ.le)
    · intro x j _
      refine Nat.le_of_dvd (pos (M x)) ?_
      exact (Finset.prod_dvd_prod_of_subset _ _ (M x).q (subset_univ _)).trans
        (dvd_of_eq (M x).total)
    · exact (Calc.const 1).congr fun x => by simp [T,D.before_zero]
    intro C Θ g t j cj hj last
    let u y : Fin (D.size (g y)) := ⟨j y,hj y⟩
    have ck := h t ((D.scope t).decode cj hj)
    apply (ck.mul last).congr
    intro y
    unfold T
    have e := D.before_insert (g y) (u y)
    exact ((congrArg (fun r => ∏ i ∈ r, (M (g y)).q i) e.1).trans (prod_insert e.2)).symm
  exact ht.congr fun x => by simp only [T,D.before_all,(M x).total]

end Bundle

end BSV2.RAM.Gen
