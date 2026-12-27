import BSV2.GenIterate

/-! Product of arbitrary elements and iterated powering in monic
quotients, with the RAM work of each coordinate charged explicitly. -/
namespace BSV2.RAM.Gen.Elt
open Polynomial AdjoinRoot Appendix.Gen.Emit Finset
variable {A : Type} {Γ : Scope A} {b : ℕ} [Fact (1<b)] {Q : A → (ZMod b)[X]}
  {E : Ext Γ Q} {v w : ∀ x, AdjoinRoot (Q x)} {n : A → ℕ}

theorem mul (h : Elt E v) (k : Elt E w) : Elt E (fun x => v x*w x) := by
  let F x i := of (Q x) (coord (E.monic x) (v x) i) * root (Q x)^i * w x
  have H : Elt E (fun x => ∑ i ∈ range (Q x).natDegree, F x i) := by
    apply Elt.sum (F:=F) E E.degree E.small
    intro B Δ f p i ci hi
    have hs : Short Δ.toFrame i := (p.short E.small).mono fun y => (hi y).le
    exact (((k.scope p).mulRootPow ci hs).scale ((h.scope p).get ci hi)).congr
      fun _ => by simp only [F,mul_assoc,mul_comm]
  apply H.congr
  intro x
  unfold F
  rw [← sum_mul,coord.cover]

theorem pow (h : Elt E v) (cn : Calc Γ n) (hn : Short Γ.toFrame n) :
    Elt E (fun x => v x^n x) := by
  apply Elt.loop (F:=fun x i => v x^i) E cn hn
  · exact (one E).congr fun _ => (pow_zero _).symm
  intro B Δ f p i _ _ t
  exact (t.mul (h.scope p)).congr fun _ => (pow_succ ..).symm

theorem powConst (h : Elt E v) (d : ℕ) : Elt E (fun x => v x^d) :=
  h.pow (.const d) (.const d)

theorem towers (h : Elt E v) (d : ℕ) (cn : Calc Γ n) (hn : Short Γ.toFrame n) :
    Elt E (fun x => v x^(d^n x)) := by
  apply Elt.loop (F:=fun x i => v x^(d^i)) E cn hn
  · exact h.congr fun _ => by simp
  intro B Δ f p i _ _ t
  exact (t.powConst d).congr fun _ => by rw [← pow_mul,← pow_succ]

end BSV2.RAM.Gen.Elt
