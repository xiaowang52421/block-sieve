import BSV2.LunaScaleGridAtlas

/-! The cardinality of a padded axis is visible, including mixed requests. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit SparseCount Tensor.Padding
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {m : A → ℕ} {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}

theorem axis_card_old {g G : ℕ} {J : Fin g → Type} [∀ i, Fintype (J i)]
    (j : Fin G) (h : j.val < g) :
    Fintype.card (Axis J j) = Fintype.card (J ⟨j.val,h⟩) :=
  Fintype.card_congr (axisEquiv j h)

theorem padded_arity (h : Atlas Γ U) (t : Link Γ Δ f)
    (j : ∀ y, Fin (padded (m (f y)))) (cj : Calc Δ (fun y => (j y).val)) :
    Calc Δ (fun y => Fintype.card (Axis (I (f y)) (j y))) ∧
      Short Δ.toFrame (fun y => Fintype.card (Axis (I (f y)) (j y))) := by
  classical
  let P (y : B) := (j y).val < m (f y)
  have d : Detect Δ P := cj.less (h.count.scope t)
  have yes {C : Type} {Θ : Scope C} {v : C → B} (u : Link Δ Θ v)
      (hp : ∀ z, P (v z)) :
      Calc Θ (fun z => Fintype.card (Axis (I (f (v z))) (j (v z)))) ∧
        Short Θ.toFrame (fun z => Fintype.card (Axis (I (f (v z))) (j (v z)))) := by
    let j' (z : C) : Fin (m (f (v z))) := ⟨(j (v z)).val,hp z⟩
    obtain ⟨c,s⟩ := h.arity (t.trans u) (j:=j') (cj.scope u)
    have eq (z : C) : Fintype.card (I (f (v z)) (j' z)) =
        Fintype.card (Axis (I (f (v z))) (j (v z))) :=
      (axis_card_old (j (v z)) (hp z)).symm
    exact ⟨c.congr eq,s.congr eq⟩
  have no {C : Type} {Θ : Scope C} {v : C → B} (_u : Link Δ Θ v)
      (hp : ∀ z, ¬P (v z)) :
      Calc Θ (fun z => Fintype.card (Axis (I (f (v z))) (j (v z)))) ∧
        Short Θ.toFrame (fun z => Fintype.card (Axis (I (f (v z))) (j (v z)))) := by
    have eq (z : C) : 1 = Fintype.card (Axis (I (f (v z))) (j (v z))) :=
      (axis_card_new (j (v z)) (hp z)).symm
    exact ⟨(Calc.const 1).congr eq,(Bound.const 1).congr eq⟩
  constructor
  · exact d.cases (fun u hp => (yes u hp).1) (fun u hp => (no u hp).1)
  · obtain ⟨i,hi⟩ := (yes (Δ.sub (Subtype.val : {y // P y} → B)) (fun z => z.property)).2
    obtain ⟨k,hk⟩ := (no (Δ.sub (Subtype.val : {y // ¬P y} → B)) (fun z => z.property)).2
    refine ⟨max i k,fun y => ?_⟩
    have hy : 0 < Δ.control y := by have := Δ.control.two y; omega
    by_cases hp : P y
    · exact (hi ⟨y,hp⟩).trans (Nat.pow_le_pow_right hy (le_max_left i k))
    · exact (hk ⟨y,hp⟩).trans (Nat.pow_le_pow_right hy (le_max_right i k))

theorem paddedAtlas (h : Atlas Γ U) : Atlas Γ (padKeys U) :=
  ⟨h.count.padded h.short,short_padded h.short,fun _ _ _ t j cj => padded_arity h t j cj⟩

end BSV2.RAM.Gen

