import BSV2.GenMultiply

/-! Arrays of elements, flattened into equal-length coordinate rows. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {n m i : A → ℕ}
  {F : ∀ x, ℕ → AdjoinRoot (Q x)} {G : ∀ x, ℕ → ℕ → AdjoinRoot (Q x)}

def Elements (E : Ext Γ Q) (m : A → ℕ) (F : ∀ x, ℕ → AdjoinRoot (Q x)) :=
  Rows Γ m (fun x => (Q x).natDegree)
    (fun x i j => (coord (E.monic x) (F x i) j).val)

theorem Elements.scope (h : Elements E m F) (p : Link Γ Δ f) :
    Elements (E.scope p) (fun y => m (f y)) (fun y => F (f y)) := Rows.scope h p

theorem Elements.get (h : Elements E m F) (ci : Calc Γ i) (hi : ∀ x, i x<m x) :
    Elt E (fun x => F x (i x)) := Rows.get h ci hi

theorem Elements.make (s : ∀ {B : Type} {Δ : Scope B} {f : B → A}, ∀ p : Link Γ Δ f,
    ∀ {i : B → ℕ}, Calc Δ i → (∀ y, i y<m (f y)) →
      Elt (E.scope p) (fun y => F (f y) (i y))) : Elements E m F := by
  intro B Δ f p i ci hi
  exact s p ci hi

theorem Elements.loop [NeZero b] (E : Ext Γ Q) (cn : Calc Γ n) (hn : Short Γ.toFrame n)
    (cm : Calc Γ m) (hm : Short Γ.toFrame m)
    (base : Elements E m (fun x => G x 0))
    (next : ∀ {B : Type} {Δ : Scope B} {f : B → A}, ∀ p : Link Γ Δ f,
      ∀ {i : B → ℕ}, Calc Δ i → (∀ y, i y<n (f y)) →
        Elements (E.scope p) (fun y => m (f y)) (fun y => G (f y) (i y)) →
        Elements (E.scope p) (fun y => m (f y)) (fun y => G (f y) (i y+1))) :
    Elements E m (fun x => G x (n x)) := by
  let d x := (Q x).natDegree
  let R x i j k := (coord (E.monic x) (G x i j) k).val
  let H x i j := R x i (j/d x) (j%d x)
  have go : Next Γ n (fun x => m x*d x) H := by
    intro B Δ f p i ci hi prev
    have t := Table.rows (n:=fun y => m (f y)) (F:=fun y => R (f y) (i y))
      prev (E.degree.scope p)
    exact Rows.table (next p ci hi t) (E.degree.scope p)
  exact Table.rows (cn.vector (F:=H) hn (cm.mul E.degree) (hm.mul E.small)
    (.const b) (fun _ _ _ _ _ => (ZMod.val_lt _).le) (Rows.table base E.degree) go) E.degree

end BSV2.RAM.Gen
