import BSV2.GenDecode

/-! Integer arithmetic for the layout, including the inverse map
from weight keys to lengths of selected frequency intervals. -/
namespace BSV2.RAM.Gen
open Layout Appendix.Gen.Emit
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {p : ℕ} {n S L w T u z a : A → ℕ} {P : ∀ x, Layout (S x)}

structure Shape (Γ : Scope A) {S : A → ℕ} (P : ∀ x, Layout (S x)) : Prop where
  size : Calc Γ S
  rank : Calc Γ (fun x => (P x).e)
  rows : Calc Γ (fun x => (P x).r)
  period : Calc Γ (fun x => (P x).N)

theorem Setup.shape [Fact p.Prime] (h : Setup Γ p n L S) :
    Shape Γ (fun x => (h.ready x).layout) := ⟨h.size,h.rank,h.rows,h.period⟩

namespace Shape

theorem scope (h : Shape Γ P) (t : Link Γ Δ f) : Shape Δ (fun y => P (f y)) :=
  ⟨h.size.scope t,h.rank.scope t,h.rows.scope t,h.period.scope t⟩

theorem lengths (h : Shape Γ P) (c : Calc Γ T) (cu : Calc Γ u) (hu : ∀ x, u x<(P x).r)
    (q : Fin 4) : Calc Γ (fun x => ((P x).lenKey (T x) (u x) (hu x) q).val) := by
  have ce := c.quot h.rank.third (fun x => third_pos (P x).rankPos)
  have ht x := third_pos (P x).lanesPos
  exact (h.period.runLen h.rows.third ce (.const 0) ht).sub
    (h.period.runLen h.rows.third ce (cu.add (.const q.val)) ht)

theorem key (h : Shape Γ P) (ch : Calc Γ (fun x => H (n x))) (cw : Calc Γ w) :
    Calc Γ (fun x => code ((P x).key (n x) (w x))) := by
  have cj := cw.quot h.rows fun x => (P x).lanesPos
  have cu := cw.rem h.rows fun x => (P x).lanesPos
  have ct := (((Calc.const 2).mul ch).sub cj).mul h.size
  have q := h.lengths ct cu (fun x => Nat.mod_lt _ (P x).lanesPos)
  exact (Calc.typeOfLayer ch cj).add ((Calc.const 5).mul
    ((q 0).add ((Calc.const 7).mul ((q 1).add ((Calc.const 7).mul
      ((q 2).add ((Calc.const 7).mul (q 3))))))))

theorem reach (h : Shape Γ P) (cz : Calc Γ z) (ca : Calc Γ a) :
    Calc Γ (fun x => (P x).reachAt (decode (z x)) (a x)) := by
  have t := cz.rem (.const 5) fun _ => by decide
  have c := t.mul h.size
  have he x := third_pos (P x).rankPos
  have r := c.quot h.rank.third he
  have q := (h.rank.third.charge c ca he).rem (.const 4) (fun _ => by decide)
  have d := cz.digit q (fun _ => Nat.mod_lt _ (by decide))
  have y := h.period.runLen h.rows.third r (.const 0) (fun x => third_pos (P x).lanesPos)
  exact (t.test (.const 3)).ite h.period ((t.test (.const 4)).ite (.const 0) (y.sub d))

end Shape
end BSV2.RAM.Gen
