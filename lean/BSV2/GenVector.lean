import BSV2.GenRows

/-! A recurrence with a variable-dimensional state. No step executes
once for each possible vector. It executes once per output coordinate. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {X : Type} {Γ : Scope X} {m n W : X → ℕ} {F : X → ℕ → ℕ → ℕ}

def Next (Γ : Scope X) (n m : X → ℕ) (F : X → ℕ → ℕ → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Scope Y⦄ ⦃f : Y → X⦄, Link Γ Δ f →
    ∀ ⦃i : Y → ℕ⦄, Calc Δ i → (∀ y, i y < n (f y)) →
      Table Δ (fun y => m (f y)) (fun y => F (f y) (i y)) →
      Table Δ (fun y => m (f y)) (fun y => F (f y) (i y+1))

theorem Next.step (s : Next Γ n m F) (cm : Calc Γ m) (base : Table Γ m (fun x => F x 0)) :
    Step Γ (fun x => (n x+1)*m x) (flat m F) := by
  intro Y Δ f p j cj hj prev
  have hm y : 0 < m (f y) := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt (hj y))
  let i y := j y/m (f y)
  have ci : Calc Δ i := cj.calc.quot (cm.scope p) hm
  have cr := cj.calc.rem (cm.scope p) hm
  have hr y := Nat.mod_lt (j y) (hm y)
  have hl y : i y ≤ n (f y) := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (hm y)).mpr (hj y))
  apply (ci.eq (.const 0)).cases
  · intro Z Ξ g q h
    apply (base (p.trans q) (cr.scope q) (fun z => hr _)).congr
    intro z
    change F _ 0 _ = F (f (g z)) (i (g z)) _
    rw [h]
    rfl
  intro Z Ξ g q h
  have cd := (ci.scope q).sub (.const 1)
  have hi z : i (g z)-1 < n (f (g z)) :=
    (Nat.sub_lt (Nat.pos_of_ne_zero (h z)) Nat.one_pos).trans_le (hl _)
  have hc z : (i (g z)-1+1)*m (f (g z)) ≤ j (g z) := by
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (h z))]
    exact Nat.div_mul_le_self ..
  have t := Table.row (F:=fun z => F (f (g z))) (prev.scope q)
    (cm.scope (p.trans q)) cd hc
  apply ((s (p.trans q) cd hi t).get (cr.scope q) (fun z => hr _)).congr
  intro z
  simp only [Nat.sub_add_cancel (Nat.pos_of_ne_zero (h z)),Function.comp_apply,flat,i]

theorem Calc.history (cn : Calc Γ n) (hn : Short Γ.toFrame n)
    (cm : Calc Γ m) (hm : Short Γ.toFrame m)
    (hw : Wide Γ.toFrame W) (hv : ∀ x i, i≤n x → ∀ j, j<m x → F x i j ≤ W x)
    (base : Table Γ m (fun x => F x 0)) (s : Next Γ n m F) :
    Rows Γ (fun x => n x+1) m F := by
  apply Table.rows _ cm
  have H x j (hj : j<(n x+1)*m x) : flat m F x j ≤ W x := by
    have hp := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
    exact hv _ _ (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr hj)) _ (Nat.mod_lt _ hp)
  have C := (cn.add (.const 1)).mul cm
  have S := (hn.add (.const 1)).mul hm
  intro Y Δ f p i ci hi
  apply (C.scope p).tabulate (p.short S) (p.wide hw) (fun _ => H _)
    ((s.step cm base).scope p)
  intro Z Ξ g q t
  exact t.get (ci.scope q) fun _ => hi _

theorem Calc.vector (cn : Calc Γ n) (hn : Short Γ.toFrame n)
    (cm : Calc Γ m) (hm : Short Γ.toFrame m)
    (hw : Wide Γ.toFrame W) (hv : ∀ x i, i≤n x → ∀ j, j<m x → F x i j ≤ W x)
    (base : Table Γ m (fun x => F x 0)) (s : Next Γ n m F) :
    Table Γ m (fun x => F x (n x)) :=
  (cn.history hn cm hm hw hv base s).get cn fun _ => Nat.lt_succ_self _

end BSV2.RAM.Gen
