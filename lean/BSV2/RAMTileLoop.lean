import BSV2.RAMTileArray
import BSV2.RAMWorkLoop

/-! All tiles are actually visited. The clock multiplies the time
of one complete butterfly by the number of tiles. -/
namespace BSV2.RAM.Tile
open Appendix.Gen.Emit Planes
variable {X : Type} {Γ : Frame X} {k t a : X → ℕ} {b : ℕ} [NeZero b]

variable {M : ∀ x, Stack (t x) b (k x)}

omit [NeZero b] in
theorem cell (hl : Frozen Γ (fun x => 2^k x)) :
    Frozen Γ (fun x => cellSize (k x)) := hl.add hl

theorem batch (ha : Frozen Γ a) (hk : Frozen Γ k) (hl : Frozen Γ (fun x => 2^k x))
    (ht : Quick Γ t) (hs : Wide Γ (fun x => 2^((b+1)*2^k x)))
    (hm : ∀ x, Mask (Γ.mem x) (a x) (M x)) :
    Work Γ (fun x => t x*(time b (k x)+1))
      (fun x w => Keeps (a x) (t x*cellSize (k x)) (Γ.mem x) w ∧
        Mask w (a x) (flips (M x))) := by
  let I x := Partial (Γ.mem x) (a x) (M x)
  refine (Work.loop (I:=I) (R:=fun x => time b (k x)) ht (fun x => (hm x).init) ?_).post
    fun _ _ hw => hw.finish
  intro Y Δ f p i ci hi G
  have ca := (ha p).add (ci.num.mul (cell hl p))
  have run := perform ca (hk p) (hl p) (p.wide hs) (fun y => (G y).current (hi y))
  exact run.post fun y _ hw => (G y).next (hi y) hw.1 hw.2

end BSV2.RAM.Tile
