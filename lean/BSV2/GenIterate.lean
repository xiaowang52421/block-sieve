import BSV2.GenModulus

/-! Iteration in a quotient stores only its basis coordinates per
stage. No bound on the cardinality of the quotient is used. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Finset
variable {A : Type} {Γ : Scope A} {b : ℕ} [NeZero b] {Q : A → (ZMod b)[X]}
  {E : Ext Γ Q} {v : ∀ x, AdjoinRoot (Q x)} {n : A → ℕ}
  {F : ∀ x, ℕ → AdjoinRoot (Q x)}

theorem Elt.loop (E : Ext Γ Q) (cn : Calc Γ n) (hn : Short Γ.toFrame n)
    (base : Elt E (fun x => F x 0))
    (next : ∀ {B : Type} {Δ : Scope B} {f : B → A}, ∀ p : Link Γ Δ f,
      ∀ {i : B → ℕ}, Calc Δ i → (∀ y, i y<n (f y)) →
        Elt (E.scope p) (fun y => F (f y) (i y)) →
        Elt (E.scope p) (fun y => F (f y) (i y+1))) :
    Elt E (fun x => F x (n x)) := by
  let G x i j := (coord (E.monic x) (F x i) j).val
  apply cn.vector (F:=G) hn E.degree E.small (.const b)
    (fun _ _ _ _ _ => (ZMod.val_lt _).le) base
  intro B Δ f p i ci hi h
  exact next p ci hi h

theorem Elt.sum (E : Ext Γ Q) (cn : Calc Γ n) (hn : Short Γ.toFrame n)
    (s : ∀ {B : Type} {Δ : Scope B} {f : B → A}, ∀ p : Link Γ Δ f,
      ∀ {i : B → ℕ}, Calc Δ i → (∀ y, i y<n (f y)) →
        Elt (E.scope p) (fun y => F (f y) (i y))) :
    Elt E (fun x => ∑ i ∈ range (n x), F x i) := by
  apply loop (F:=fun x j => ∑ i ∈ range j, F x i) E cn hn
  · exact (zero E).congr fun _ => by simp
  intro B Δ f p i ci hi h
  exact (h.add (s p ci hi)).congr fun _ => (sum_range_succ ..).symm

omit [NeZero b] in
theorem Elt.mulRootPow [Fact (1<b)] (h : Elt E v) (cn : Calc Γ n) (hn : Short Γ.toFrame n) :
    Elt E (fun x => v x * root (Q x)^n x) := by
  apply Elt.loop (F:=fun x i => v x * root (Q x)^i) E cn hn
  · exact h.congr fun _ => by simp
  intro B Δ f p i _ _ t
  exact t.shift.congr fun _ => by rw [pow_succ,mul_assoc]

end BSV2.RAM.Gen
