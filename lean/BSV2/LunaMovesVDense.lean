import BSV2.GenGridNumber
import BSV2.GenMultiply

/-! Query the source and the total scale of one tensor monomial tick. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync SparseCount Finset
variable {A : Type} {Γ : Scope A} {m n k : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}
  {Y : ∀ x, Address (I x)}

namespace Atlas
variable {h : Atlas Γ U}

/-- The source tuple for one tick is addressable axis by axis. -/
theorem Point.tickSource (q : h.Point Y) (v : h.Visible E n P)
    (ck : Calc Γ k) (hk : ∀ x, k x < n x) :
    h.Point (fun x i => (P x i (k x)).src (Y x i)) := by
  intro B Δ f t j cj
  exact ((v.atGroup t cj) (.refl _) (ck.scope t) (fun y => hk (f y)) (q t cj)).source

/-- Its flattened mixed-radix source ordinal is computable. -/
theorem Point.tickSourceNumber (q : h.Point Y) (v : h.Visible E n P)
    (ck : Calc Γ k) (hk : ∀ x, k x < n x)
    (hw : Wide Γ.toFrame (fun x => Fintype.card (Address (I x)))) :
    Calc Γ (fun x => (Radix.code (U x)
      (fun i => (P x i (k x)).src (Y x i))).val) :=
  (q.tickSource v ck hk).number hw

variable [Fact (1<b)]

/-- The scalar for a tensor monomial is the product of the axis scalars. -/
theorem Point.tickScale (q : h.Point Y) (v : h.Visible E n P)
    (ck : Calc Γ k) (hk : ∀ x, k x < n x) :
    Elt E (fun x => ∏ i : Fin (m x), (P x i (k x)).scale (Y x i)) := by
  let F (x : A) (i : ℕ) : AdjoinRoot (Q x) :=
    if hi : i < m x then (P x ⟨i,hi⟩ (k x)).scale (Y x ⟨i,hi⟩) else 1
  let G (x : A) (j : ℕ) := ∏ i ∈ range j, F x i
  have hg : Elt E (fun x => G x (m x)) := by
    apply Elt.loop (F:=G) E h.count h.short
    · exact (Elt.one E).congr (fun x => by simp only [G,prod_range_zero])
    intro B Δ f t i ci hi prev
    let j (y : B) : Fin (m (f y)) := ⟨i y, hi y⟩
    have cj : Calc Δ (fun y => (j y).val) := ci
    have val := ((v.atGroup t cj) (.refl _) (ck.scope t) (fun y => hk (f y))
      (q t cj)).scale
    have hf : Elt (E.scope t) (fun y => F (f y) (i y)) := val.congr
      (fun y => by simp only [F,hi y,↓reduceDIte]; rfl)
    exact (prev.mul hf).congr (fun y => (prod_range_succ (F (f y)) (i y)).symm)
  apply hg.congr
  intro x
  dsimp only [G]
  rw [← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro i _
  simp only [F,i.isLt,↓reduceDIte]

end Atlas
end BSV2.RAM.Gen

