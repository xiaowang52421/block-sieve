import BSV2.GenKey

/-! Fixed integer encoding of a key. Both extraction and evaluation
are uniform over all inputs, even for unused key numbers. -/
namespace BSV2.Layout

def readDigit (z i : ℕ) := z/(5*7^i)%7
def decode (z : ℕ) : WeightKey :=
  (⟨z%5,Nat.mod_lt _ (by decide)⟩,fun i => ⟨readDigit z i.val,Nat.mod_lt _ (by decide)⟩)

theorem decode_code (t : WeightKey) : decode (code t) = t := by
  have := (t.2 0).isLt
  have := (t.2 1).isLt
  have := (t.2 2).isLt
  have := (t.2 3).isLt
  apply Prod.ext
  · apply Fin.ext
    simp only [decode,code]
    omega
  funext i
  apply Fin.ext
  fin_cases i <;> norm_num [decode,code,readDigit] <;> omega

end BSV2.Layout

namespace BSV2.RAM.Gen
open Layout Appendix.Gen.Emit
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {e r a n j z : A → ℕ}

theorem Calc.third (c : Calc Γ a) : Calc Γ (fun x => BSV2.third (a x)) :=
  (c.add (.const 2)).quot (.const 3) fun _ => by decide

theorem Calc.runLen (cn : Calc Γ n) (cr : Calc Γ r) (ca : Calc Γ a) (cj : Calc Γ j)
    (hr : ∀ x, 0<r x) :
    Calc Γ (fun x => Layout.runLen (n x) (r x) (a x) (j x)) :=
  cn.min (((ca.add cr).sub cj).quot cr hr)

theorem Calc.charge (ce : Calc Γ e) (ca : Calc Γ a) (cj : Calc Γ j) (he : ∀ x, 0<e x) :
    Calc Γ (fun x => Layout.charge (e x) (a x) (j x)) :=
  (((cj.add ce).sub (.const 1)).sub (ca.rem ce he)).quot ce he

theorem Calc.digit (cz : Calc Γ z) (ci : Calc Γ j) (hj : ∀ x, j x<4) :
    Calc Γ (fun x => readDigit (z x) (j x)) := by
  have d := ci.finite (fun i => 5*7^i) 4 hj
  exact (cz.quot d (fun _ => by positivity)).rem (.const 7) (fun _ => by decide)

theorem Calc.leTest (ca : Calc Γ a) (cj : Calc Γ j) : Detect Γ (fun x => a x≤j x) :=
  (cj.less ca).neg.congr fun _ => not_lt

theorem Calc.typeOfLayer (ch : Calc Γ (fun x => H (n x))) (cj : Calc Γ j) :
    Calc Γ (fun x => (Layout.typeOfLayer (n x) (j x)).val) := by
  have d := (Calc.const 2).mul ch
  have h := ((cj.add (.const 3)).leTest d).ite (.const 3)
    ((d.less cj).ite (.const 4) ((Calc.const 2).min (d.sub cj)))
  exact h.congr fun x => by unfold Layout.typeOfLayer; split_ifs <;> rfl

end BSV2.RAM.Gen
