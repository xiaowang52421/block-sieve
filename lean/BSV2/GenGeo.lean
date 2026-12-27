import BSV2.GenExecute
import BSV2.Prepare

/-! A logarithmic-depth binary powering loop, with the geometric sum
in the same state. Shifts extract prefixes of a word. -/
namespace BSV2.RAM.Gen
open Polynomial Appendix.Gen.Emit
variable {A : Type} {Γ : Scope A} {b : ℕ} [Fact (1<b)] {Q : A → (ZMod b)[X]}
  {E : Ext Γ Q} {z : ∀ x, AdjoinRoot (Q x)} {n h : A → ℕ}

omit [Fact (1<b)] in
theorem Calc.shr (cn : Calc Γ n) (ch : Calc Γ h) :
    Calc Γ (fun x => n x/2^h x) := by
  have H x : Op.shr.run (n x) (h x) = n x/2^h x := Nat.shiftRight_eq_div_pow ..
  exact (Calc.op .shr cn ch (cn.wide.mono (fun x => by rw [H]; exact Nat.div_le_self ..))).congr H

omit [Fact (1<b)] in
theorem bits_back {h i n : ℕ} (hi : i<h) : n/2^(h-i) = n/2^(h-(i+1))/2 := by
  rw [Nat.div_div_eq_div_mul,← pow_succ,show h-(i+1)+1=h-i by omega]

theorem Elt.geo (hz : Elt E z) (ch : Calc Γ h) (hh : Short Γ.toFrame h) (cn : Calc Γ n) :
    Elt E (fun x => (BSV2.geo (z x) (h x) (n x)).1) ∧
    Elt E (fun x => (BSV2.geo (z x) (h x) (n x)).2) := by
  let V x i := BSV2.geo (z x) i (n x/2^(h x-i))
  let F x i j := if j=0 then (V x i).1 else (V x i).2
  have H : Elements E (fun _ => 2) (fun x => F x (h x)) := by
    apply Elements.loop (G:=F) E ch hh (.const 2) (.const 2)
    · apply Elements.make
      intro B Δ f t i ci _
      exact Elt.ite (ci.test (.const 0)) (.one _) (.zero _)
    intro B Δ f t i ci hi state
    have u : Elt (E.scope t) (fun y => (V (f y) (i y)).1) :=
      state.get (.const 0) (fun _ => by decide)
    have s : Elt (E.scope t) (fun y => (V (f y) (i y)).2) :=
      (state.get (.const 1) (fun _ => by decide)).congr fun _ => by simp [F]
    have q := u.mul u
    have a := s.add (u.mul s)
    have d := (cn.scope t).shr ((ch.scope t).sub (ci.add (.const 1)))
    have even := (d.rem (.const 2) (fun _ => by decide)).test (.const 0)
    have e y : V (f y) (i y+1) =
        let w := V (f y) (i y)
        let r := w.1*w.1
        let a := w.2+w.1*w.2
        if (n (f y)/2^(h (f y)-(i y+1)))%2=0 then (r,a) else (r*z (f y),a+r) := by
      unfold V
      rw [BSV2.geo,bits_back (n:=n (f y)) (hi y)]
    have c : Elt (E.scope t) (fun y => (V (f y) (i y+1)).1) := by
      apply (Elt.ite even q (q.mul (hz.scope t))).congr
      intro y
      rw [e]
      split <;> rfl
    have g : Elt (E.scope t) (fun y => (V (f y) (i y+1)).2) := by
      apply (Elt.ite even a (a.add q)).congr
      intro y
      rw [e]
      split <;> rfl
    apply Elements.make
    intro C Θ g' r j cj _
    exact Elt.ite (cj.test (.const 0)) (c.scope r) (g.scope r)
  constructor
  · exact (H.get (.const 0) (fun _ => by decide)).congr fun _ => by simp [F,V]
  · exact (H.get (.const 1) (fun _ => by decide)).congr fun _ => by simp [F,V]

end BSV2.RAM.Gen
