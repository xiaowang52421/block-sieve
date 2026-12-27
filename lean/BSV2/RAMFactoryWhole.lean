import BSV2.AppendixScaleFactorySliceWhole

/-! Charge the complete call and prove that populating the data buffer does
not overwrite any raw seed word. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice
variable {X : Type} {Γ : Frame X} {b c p r l : ℕ} {f : Provider b}

theorem Work.whole {q : X → Call} {time : X → ℕ} {post : X → Mem → Prop}
    (ha : Available Γ q)
    (hr : ∀ x, WholeRun f l c p (q x) (Γ.mem x) (time x) (post x)) :
    Work Γ time post :=
  Work.call (wholeCode f l) (ha.args c) (wordWide ha.input (p+2))
    (fun x => hr x (Γ.regs x))

theorem before_buffer {m S t G F N U n k : ℕ}
    (h : Placement f m S c p t G F N U n k) :
    (board (boardAt m c t) G F N U (2*n) k).mirror ≤ Slice.dataAt m c t := by
  have h₀ := (Nat.le_add_right ..).trans h.gap
  unfold buf Board.stop at h₀
  refine le_trans ?_ ((le_max_left ..).trans h₀)
  apply le_trans _ (Nat.le_add_right ..)
  simp only [board,Ports.block,Grid.Score.maskAt]
  omega

end BSV2.RAM
