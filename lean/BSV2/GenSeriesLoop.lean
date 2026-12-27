import BSV2.GenSeriesRows

/-! Iterate on a rectangular array while accounting for every extension coordinate. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {m n i : A → ℕ}
  {V W : ∀ x, ℕ → AdjoinRoot (Q x)}

variable [NeZero b] {F : ∀ x, ℕ → ℕ → AdjoinRoot (Q x)}

theorem Values.loop (E : Ext Γ Q) (cn : Calc Γ n) (hn : Short Γ.toFrame n)
    (cm : Calc Γ m) (hm : Short Γ.toFrame m)
    (base : Values E m (fun x => F x 0))
    (next : ∀ {B : Type} {Δ : Scope B} {f : B → A}, ∀ t : Link Γ Δ f,
      ∀ {i : B → ℕ}, Calc Δ i → (∀ y, i y<n (f y)) →
        Values (E.scope t) (fun y => m (f y)) (fun y => F (f y) (i y)) →
        Values (E.scope t) (fun y => m (f y)) (fun y => F (f y) (i y+1))) :
    Values E m (fun x => F x (n x)) := by
  let G x i := flat (fun x => (Q x).natDegree)
    (sequenceDigits E (fun y => F y i)) x
  apply Values.from_table
  apply cn.vector (F:=G) hn (cm.mul E.degree) (hm.mul E.small) (.const b)
    (fun _ _ _ _ _ => (ZMod.val_lt _).le) base.table
  intro B Δ f t i ci hi prev
  exact (next t ci hi (Values.from_table prev)).table

end BSV2.RAM.Gen
