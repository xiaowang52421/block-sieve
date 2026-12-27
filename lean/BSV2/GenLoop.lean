import BSV2.GenFill

/-! Bounded scalar recursion with the cost of every intermediate
computation included. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {X : Type} {Γ : Scope X} {n W a : X → ℕ} {F : X → ℕ → ℕ}

theorem Calc.scan (hc : Calc Γ n) (hn : Short Γ.toFrame n)
    (hw : Wide Γ.toFrame W) (hv : ∀ x j, j≤n x → F x j ≤ W x)
    (base : Calc Γ (fun x => F x 0))
    (step : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      ∀ {i : Y → ℕ}, Calc Δ i → (∀ y, i y < n (f y)) →
        Calc Δ (fun y => F (f y) (i y)) → Calc Δ (fun y => F (f y) (i y+1))) :
    Table Γ (fun x => n x+1) F := by
  have go : Step Γ (fun x => n x+1) F := by
    intro Y Δ f p i hi hl prev
    apply (hi.calc.eq (.const 0)).cases
    · intro Z Ξ g q hz
      exact (base.scope (p.trans q)).congr fun z => by simp only [hz,Function.comp_apply]
    intro Z Ξ g q hz
    have hj := (hi.calc.scope q).sub (.const 1)
    have hlt z : i (g z)-1 < i (g z) := Nat.sub_lt (Nat.pos_of_ne_zero (hz z)) Nat.one_pos
    have hle z := (hlt z).trans_le (Nat.le_of_lt_succ (hl (g z)))
    exact (step (p.trans q) hj hle (prev q hj hlt)).congr
      (fun z => by simp only [Nat.sub_add_cancel (Nat.pos_of_ne_zero (hz z)),Function.comp_apply])
  intro Y Δ f p i hi hl
  apply ((hc.add (.const 1)).scope p).tabulate (p.short (hn.add (.const 1))) (p.wide hw)
    (fun _ _ hj => hv _ _ (Nat.le_of_lt_succ hj)) (go.scope p)
  intro Z Ξ g q ht
  exact ht.get (hi.scope q) (fun _ => hl _)

theorem Calc.loop (hc : Calc Γ n) (hn : Short Γ.toFrame n)
    (hw : Wide Γ.toFrame W) (hv : ∀ x j, j≤n x → F x j ≤ W x)
    (base : Calc Γ (fun x => F x 0))
    (step : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      ∀ {i : Y → ℕ}, Calc Δ i → (∀ y, i y < n (f y)) →
        Calc Δ (fun y => F (f y) (i y)) → Calc Δ (fun y => F (f y) (i y+1))) :
    Calc Γ (fun x => F x (n x)) :=
  (hc.scan hn hw hv base step).get hc fun _ => Nat.lt_succ_self _

theorem Table.cache (h : Table Γ n F) (hc : Calc Γ n) (hn : Short Γ.toFrame n)
    (hw : Wide Γ.toFrame W) (hv : ∀ x j, j<n x → F x j ≤ W x)
    (next : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      Table Δ (fun y => n (f y)) (fun y => F (f y)) → Calc Δ (fun y => a (f y))) :
    Calc Γ a :=
  hc.tabulate hn hw hv (fun _ _ _ p _ c hi _ => h p c.calc hi) next

end BSV2.RAM.Gen
