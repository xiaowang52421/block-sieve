import BSV2.RAMRowIndex

/-! The dimensions are kept in live registers. Their changes of
radix use fixed arithmetic even when the layer is very long. -/
namespace BSV2.RAM.RowMem
open Wave Boundary Planes Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {n S L a : X → ℕ} {b : ℕ} {P : ∀ x, Layout (S x)}
  {A : ∀ x, Tags (n x) (S x)} {v : ∀ x, BSV2.Small (n x) → ZMod b}

structure Shape (Γ : Frame X) (n L : X → ℕ) (P : ∀ x, Layout (S x)) : Prop where
  root : Frozen Γ (fun x => (n x).sqrt)
  height : Frozen Γ (fun x => H (n x))
  resolution : Frozen Γ S
  lane : Frozen Γ L
  cols : Frozen Γ (fun x => (P x).N)
  rows : Frozen Γ (fun x => (P x).r)
  rank : Frozen Γ (fun x => (P x).e)
  pos : ∀ x, 0 < L x

namespace Shape

theorem scope (h : Shape Γ n L P) (p : Live Γ Δ f) :
    Shape Δ (fun y => n (f y)) (fun y => L (f y)) (fun y => P (f y)) :=
  ⟨h.root.scope p,h.height.scope p,h.resolution.scope p,h.lane.scope p,h.cols.scope p,
    h.rows.scope p,h.rank.scope p,fun _ => h.pos _⟩

theorem lines (h : Shape Γ n L P) : Frozen Γ (fun x => chunks (P x).r (L x)) :=
  fun _ _ _ p =>
    (((h.rows p).add (h.lane p)).sub (.const 1)).quot (h.lane p) fun _ => h.pos _

theorem groups (h : Shape Γ n L P) : Frozen Γ (fun x => chunks (P x).N (L x)) :=
  fun _ _ _ p =>
    (((h.cols p).add (h.lane p)).sub (.const 1)).quot (h.lane p) fun _ => h.pos _

theorem size (h : Shape Γ n L P) : Frozen Γ (fun x => count (n x) (P x) (L x)) :=
  (((h.height.add (.const 3)).mul h.lines).mul h.cols).mul h.rank

theorem number (h : Shape Γ n L P) {i : ∀ x, Fin (n x).sqrt}
    (hv : Quick Γ (fun x => (A x).label (small (n x) (i x)).val)) :
    Quick Γ (fun x => (atLabel (P x) (A x) (h.pos x) (i x)).1.val) ∧
      Quick Γ (fun x => (atLabel (P x) (A x) (h.pos x) (i x)).2.val) := by
  have hS x := (A x).pos
  have hr x := (P x).lanesPos
  have ht x := third_pos (P x).rankPos
  have hu x := third_pos (hr x)
  have e := (h.rank.num.add (.const 2)).quot (.const 3) (fun _ => by decide)
  have r := (h.rows.num.add (.const 2)).quot (.const 3) (fun _ => by decide)
  have d := hv.rem h.resolution.num hS
  have m := d.quot e ht
  have k := m.quot r hu
  have j := hv.quot h.resolution.num hS
  have w := (m.rem r hu).add (h.rows.num.mul j)
  have low := w.rem h.rows.num hr
  have level := w.quot h.rows.num hr
  have line := low.quot h.lane.num h.pos
  have row := (level.mul h.lines.num).add line
  exact ⟨(((row.mul h.cols.num).add k).mul h.rank.num).add (d.rem e ht),
    low.rem h.lane.num h.pos⟩

end Shape
end BSV2.RAM.RowMem
