import BSV2.RAMWorkCall
import BSV2.RAMKernelBound

/-! Calling the proved bit transposition routine with dynamic operands. -/
namespace BSV2.RAM.Tile
open Appendix.Gen.Emit Planes
variable {X : Type} {Γ : Frame X} {k t a : X → ℕ} {b : ℕ} [NeZero b]

def cellSize (k : ℕ) := 2^k+2^k
def start (a k i : ℕ) := a+i*cellSize k

def peak (b k a : ℕ) := max (max b (2^((b+1)*2^k))) (a+2^k+2^k)

omit [NeZero b] in
theorem peak_room (b k a : ℕ) : Room b k (peak b k a) a := by
  have h : 2^(b*2^k) ≤ 2^((b+1)*2^k) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  unfold peak
  exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩

theorem perform (ha : Quick Γ a) (hk : Quick Γ k) (hl : Quick Γ (fun x => 2^k x))
    (hs : Wide Γ (fun x => 2^((b+1)*2^k x)))
    {M : ∀ x, Fin (2^k x) → V b (2^k x)}
    (hm : ∀ x, Cube.Stored (Γ.mem x) (a x) (M x)) :
    Work Γ (fun x => time b (k x)) (fun x w => Keeps (a x) (cellSize (k x)) (Γ.mem x) w ∧
      Cube.Stored w (a x) (fun i l => M x l i)) := by
  have args : Ports Γ (fun x => [k x,2^k x,a x,a x+2^k x]) :=
    .cons hk (.cons hl (.cons ha (.cons (ha.add hl) .nil)))
  have wide : Wide Γ (fun x => peak b (k x) (a x)) :=
    ((Bound.const b).max hs).max ((ha.wide.add hl.wide).add hl.wide)
  exact Work.call (transpose b) args wide fun x =>
    transpose_ok (peak_room ..) (Γ.regs x) (hm x)

end BSV2.RAM.Tile
