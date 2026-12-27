import BSV2.RAMWorkFill

/-! Scatter a computed value to each output of an injection. No
assumption is made on the unwritten part of the destination. -/
namespace BSV2.RAM
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {m n a z : X → ℕ} {k : ∀ x, Fin (m x) → Fin (n x)}

theorem Work.scatter {F : ∀ x, Fin (m x) → ℕ → Prop}
    (ha : Frozen Γ a) (hm : Quick Γ m) (hk : ∀ x, Function.Injective (k x))
    (h : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : ∀ y, Fin (m (f y))⦄, Frozen Δ (fun y => (i y).val) →
      (∀ y, Keeps (a (f y)) (n (f y)) (Γ.mem (f y)) (Δ.mem y)) →
      Quick Δ (fun y => (k (f y) (i y)).val) ∧
        ∃ v, Quick Δ v ∧ ∀ y, F (f y) (i y) (v y)) :
    Work Γ m (fun x w => Keeps (a x) (n x) (Γ.mem x) w ∧
      ∀ j, F x j (w (a x+(k x j).val))) := by
  let I x u w := Keeps (a x) (n x) (Γ.mem x) w ∧
    ∀ j : Fin (m x), j.val < u → F x j (w (a x+(k x j).val))
  have init x : I x 0 (Γ.mem x) := ⟨.refl _ _ _,fun _ e => (Nat.not_lt_zero _ e).elim⟩
  refine (Work.scan hm init ?_).post (fun _ _ p => ⟨p.1,fun j => p.2 j j.isLt⟩)
  intro Y Δ f t i ci hi H
  let j y : Fin (m (f y)) := ⟨i y,hi y⟩
  obtain ⟨ck,v,cv,hv⟩ := h t (i:=j) ci (fun y => (H y).1)
  apply Work.store ((ha t).add ck) cv
  intro y
  refine ⟨(H y).1.trans (Keeps.write_at (Nat.le_add_right ..)
    (Nat.add_lt_add_left (k (f y) (j y)).isLt _) _),fun r e => ?_⟩
  rw [write]
  split
  · next he =>
    have eq : r=j y := hk _ (Fin.ext (Nat.add_left_cancel he))
    exact eq.symm ▸ hv y
  next he =>
    have hne : r.val≠i y := fun h => he (by rw [show r=j y from Fin.ext h])
    exact (H y).2 r (by omega)

end BSV2.RAM
