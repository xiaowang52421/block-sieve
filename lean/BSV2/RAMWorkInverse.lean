import BSV2.RAMWorkScatter

/-! Invert an already stored bijection in one pass, preserving the forward table. -/
namespace BSV2.RAM
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {m n a z : X → ℕ} {k : ∀ x, Fin (m x) → Fin (n x)}

def AddrTable {M N : ℕ} (w : Mem) (a : ℕ) (e : Fin M ≃ Fin N) :=
  ∀ i, w (a+i.val) = (e i).val

theorem Work.inverse {e : ∀ x, Fin (m x) ≃ Fin (n x)}
    (ha : Frozen Γ a) (hz : Frozen Γ z) (hm : Quick Γ m) (hn : Wide Γ n)
    (disjoint : ∀ x, a x+m x ≤ z x)
    (h : ∀ x, AddrTable (Γ.mem x) (a x) (e x)) :
    Work Γ m (fun x w => Keeps (z x) (n x) (Γ.mem x) w ∧
      AddrTable w (a x) (e x) ∧ AddrTable w (z x) (e x).symm) := by
  refine (Work.scatter (k:=fun x => e x) (F:=fun _ i v => v=i.val)
    hz hm (fun x => (e x).injective) ?_).post ?_
  · intro Y Δ f t i ci H
    refine ⟨((ha t).add ci.num).read (fun y => ?_)
      ((t.wide hn).mono fun y => (e _ (i y)).isLt.le),_,ci.num,fun _ => rfl⟩
    exact (H y _ (.inl ((Nat.add_lt_add_left (i y).isLt _).trans_le
      (disjoint _)))).trans (h _ _)
  · intro x w hw
    refine ⟨hw.1,fun i => ?_,fun j => ?_⟩
    · exact (hw.1 _ (.inl ((Nat.add_lt_add_left i.isLt _).trans_le
        (disjoint _)))).trans (h _ i)
    · simpa only [Equiv.apply_symm_apply] using hw.2 ((e x).symm j)

end BSV2.RAM
