import BSV2.LunaMovesAtlasPoint
import BSV2.LunaMovesPairLink
import BSV2.GenMarksActive

/-! Detect the two bounds of the forward shear score. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Grid.Clock Sync Tensor SparseCount Finset
variable {A : Type} {Γ : Scope A} {m β : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)] [∀ x i, DecidableEq (I x i)]
  {U : ∀ x, Radix.Letters (I x)} {h : Atlas Γ U}
  {T : ∀ x i, Match (I x i)} {Y : ∀ x, Address (I x)}

theorem Atlas.Pairing.normalTest (v : h.Pairing T) (q : h.Point Y) (cβ : Calc Γ β) :
    Detect Γ (fun x => (pairPlan (pairs (T x))).normal (β x) (Y x)) := by
  have hp : Detect Γ (fun x => (β x:ℤ) < score (pairPlan (pairs (T x))).w univ (Y x)) := by
    apply ((v.marks (neg:=fun _ => false) q (.const 0)).full cβ).congr
    intro x
    rw [total_score]
    rfl
  have hn : Detect Γ (fun x => (β x:ℤ) < -score (pairPlan (pairs (T x))).w univ (Y x)) := by
    apply ((v.marks (neg:=fun _ => true) q (.const 1)).full cβ).congr
    intro x
    rw [← score_neg, total_score]
    rfl
  apply (hp.neg.and hn.neg).congr
  intro x
  simp only [Layer.normal, pairPlan, true_implies]
  omega

theorem Atlas.Pairing.changeTest {B : Type} {Δ : Scope B} {f : B → A}
    (v : h.Pairing T) (q : h.Point Y) (t : Link Γ Δ f)
    {j : ∀ y, Fin (m (f y))} (cj : Calc Δ (fun y => (j y).val)) :
    Detect Δ (fun y =>
      (pairPlan (pairs (T (f y)))).move (j y) (Y (f y) (j y)) ≠ Y (f y) (j y)) := by
  let D := h.atAxis t (j:=j) cj
  have e : Edges D (fun y => T (f y) (j y)) := by
    intro C Θ g r i ci
    exact v (t.trans r) (j:=fun z => j (g z)) (cj.scope r) (i:=i) ci
  apply (e.head (q t cj)).neg.congr
  intro y
  exact (lower_paired_ne_iff (T (f y) (j y)) (Y (f y) (j y))).symm

end BSV2.RAM.Gen
