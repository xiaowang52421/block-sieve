import BSV2.GenKey
import BSV2.RAMRowShape

/-! Unlike the polynomial preparation of each coefficient, the key
itself takes a fixed number of scalar operations. It can therefore
be recomputed in the frequency loop without any key table. -/
namespace BSV2.Appendix.Gen.Emit.Quick
variable {X : Type} {Γ : Frame X} {N r n a j : X → ℕ}

theorem thirds (h : Quick Γ r) : Quick Γ (fun x => third (r x)) :=
  (h.add (.const 2)).quot (.const 3) (fun _ => by decide)

theorem runLen (cn : Quick Γ N) (cr : Quick Γ r) (ca : Quick Γ a) (cj : Quick Γ j)
    (hr : ∀ x, 0<r x) : Quick Γ (fun x => Layout.runLen (N x) (r x) (a x) (j x)) :=
  cn.min (((ca.add cr).sub cj).quot cr hr)

theorem typeOfLayer (ch : Quick Γ (fun x => H (n x))) (cj : Quick Γ j) :
    Quick Γ (fun x => (Layout.typeOfLayer (n x) (j x)).val) := by
  have d := (Quick.const 2).mul ch
  have h := ((cj.add (.const 3)).le d).choose (.const 3)
    ((d.less cj).choose (.const 4) ((Quick.const 2).min (d.sub cj)))
  exact h.congr fun x => by unfold Layout.typeOfLayer; split_ifs <;> rfl

end BSV2.Appendix.Gen.Emit.Quick

namespace BSV2.RAM.RowMem.Shape
open Layout Appendix.Gen.Emit
variable {X : Type} {Γ : Frame X} {n L S T u w : X → ℕ} {P : ∀ x, Layout (S x)}

theorem lengths (h : Shape Γ n L P) (c : Quick Γ T) (cu : Quick Γ u) (hu : ∀ x, u x<(P x).r)
    (q : Fin 4) : Quick Γ (fun x => ((P x).lenKey (T x) (u x) (hu x) q).val) := by
  have ce := c.quot h.rank.num.thirds (fun x => third_pos (P x).rankPos)
  have ht x := third_pos (P x).lanesPos
  exact (h.cols.num.runLen h.rows.num.thirds ce (.const 0) ht).sub
    (h.cols.num.runLen h.rows.num.thirds ce (cu.add (.const q.val)) ht)

theorem key (h : Shape Γ n L P) (cw : Quick Γ w) :
    Quick Γ (fun x => code ((P x).key (n x) (w x))) := by
  have cj := cw.quot h.rows.num fun x => (P x).lanesPos
  have cu := cw.rem h.rows.num fun x => (P x).lanesPos
  have ct := (((Quick.const 2).mul h.height.num).sub cj).mul h.resolution.num
  have q := h.lengths ct cu (fun x => Nat.mod_lt _ (P x).lanesPos)
  exact (Quick.typeOfLayer h.height.num cj).add ((Quick.const 5).mul
    ((q 0).add ((Quick.const 7).mul ((q 1).add ((Quick.const 7).mul
      ((q 2).add ((Quick.const 7).mul (q 3))))))))

end BSV2.RAM.RowMem.Shape
