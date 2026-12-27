import BSV2.GenUsable

/-! Exponentiation with a cap, and integer logarithms searched over
a short interval. Intermediate values remain within the word bound. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A : Type} {Γ : Scope A} {a n k w : A → ℕ}

theorem cap_next {b : ℕ} (hb : 0<b) (w i : ℕ) :
    min (min (b^i) w * b) w = min (b^(i+1)) w := by
  rw [pow_succ]
  rcases le_total (b^i) w with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,min_eq_right (Nat.le_mul_of_pos_right _ hb),
    min_eq_right (h.trans (Nat.le_mul_of_pos_right _ hb))]

theorem Calc.exp (ca : Calc Γ a) (hp : ∀ x, 0<a x) (cn : Calc Γ n)
    (hn : Short Γ.toFrame n) (h : Wide Γ.toFrame (fun x => a x^n x)) :
    Calc Γ (fun x => a x^n x) := by
  apply cn.loop (F:=fun x i => a x^i) hn h
    (fun x _ hi => Nat.pow_le_pow_right (hp x) hi)
  · exact (Calc.const 1).congr fun _ => (pow_zero _).symm
  intro B Δ f p i _ _ c
  exact (c.mul (ca.scope p)).congr fun _ => (pow_succ ..).symm

theorem Calc.cap (ca : Calc Γ a) (hp : ∀ x, 0<a x) (cn : Calc Γ n)
    (hn : Short Γ.toFrame n) (cw : Calc Γ w) :
    Calc Γ (fun x => Min.min (a x^n x) (w x)) := by
  apply cn.loop (F:=fun x i => Min.min (a x^i) (w x)) hn cw.wide
    (fun _ _ _ => min_le_right ..)
  · exact ((Calc.const 1).min cw).congr fun _ => by rw [pow_zero]
  intro B Δ f p i _ _ c
  exact ((c.mul (ca.scope p)).min (cw.scope p)).congr fun _ => cap_next (hp _) _ _

theorem Calc.clogBound (ca : Calc Γ a) (hp : ∀ x, 1<a x) (cn : Calc Γ n)
    (ck : Calc Γ k) (hk : Short Γ.toFrame k) (hl : ∀ x, Nat.clog (a x) (n x) ≤ k x) :
    Calc Γ (fun x => Nat.clog (a x) (n x)) := by
  let P x i := n x ≤ a x^i
  have C : Calc Γ (fun x => Seed.locate (k x+1) (P x)) := by
    apply (ck.add (.const 1)).locate (hk.add (.const 1))
    intro B Δ f p i ci hi
    have hs : Short Δ.toFrame i := (p.short hk).mono fun y => Nat.le_of_lt_succ (hi y)
    exact (((ca.scope p).cap (fun _ => Nat.one_pos.trans (hp _)) ci hs
      (cn.scope p)).test (cn.scope p)).congr fun _ => min_eq_right_iff
  apply C.congr
  intro x
  have hi := Nat.lt_succ_of_le (hl x)
  have hy : P x (Nat.clog (a x) (n x)) := Nat.le_pow_clog (hp x) _
  exact le_antisymm (Seed.locate_le hi hy)
    ((Nat.clog_le_iff_le_pow (hp x)).mpr (Seed.locate_ok ⟨_,hi,hy⟩).2)

theorem Calc.clog (ca : Calc Γ a) (hp : ∀ x, 1<a x) (cn : Calc Γ n)
    (hn : Short Γ.toFrame n) : Calc Γ (fun x => Nat.clog (a x) (n x)) :=
  ca.clogBound hp cn cn hn fun x => Nat.clog_le_of_le_pow (Nat.lt_pow_self (hp x)).le

end BSV2.RAM.Gen
