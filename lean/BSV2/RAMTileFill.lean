import BSV2.RAMTileLoop
import BSV2.RAMWorkMatrix

/-! Materialize a stack and turn every tile. Both halves are filled
in one loop. The redundant copy costs one further read and write,
and removes all branches from scratch initialization. -/
namespace BSV2.RAM.Tile
open Appendix.Gen.Emit Planes
variable {X : Type} {Γ : Frame X} {k t a : X → ℕ} {b : ℕ} [NeZero b]

variable {M : ∀ x, Stack (t x) b (k x)}

def offset {k : ℕ} (j : Fin (cellSize k)) : Fin (2^k) :=
  ⟨j.val % 2^k,Nat.mod_lt _ (by positivity)⟩

def Gather (Γ : Frame X) (a : X → ℕ) (M : ∀ x, Stack (t x) b (k x)) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ ⦃r : ∀ y, Fin (t (f y))⦄ ⦃j : ∀ y, Fin (2^k (f y))⦄,
    Quick Δ (fun y => (r y).val) → Quick Δ (fun y => (j y).val) →
    (∀ y, Keeps (a (f y)) (t (f y)*cellSize (k (f y))) (Γ.mem (f y)) (Δ.mem y)) →
    PackedQuery Δ (fun y => M (f y) (r y) (j y))

theorem materialize (ha : Frozen Γ a) (ht : Frozen Γ t) (hl : Frozen Γ (fun x => 2^k x))
    (h : Gather Γ a M) :
    Work Γ (fun x => t x*cellSize (k x)) (fun x w =>
      Keeps (a x) (t x*cellSize (k x)) (Γ.mem x) w ∧ Mask w (a x) (M x)) := by
  refine (Work.matrix (V:=fun x r j => M x r (offset j)) ha ht.num (cell hl) ?_).post ?_
  · intro Y Δ f p r j cr cj hv
    exact h p cr (j:=fun y => offset (j y)) (cj.rem (hl p) (fun _ => by positivity)) hv
  intro x w hw
  refine ⟨hw.1,fun r j => ?_⟩
  let l : Fin (cellSize (k x)) := ⟨j.val,j.isLt.trans_le (Nat.le_add_right ..)⟩
  have e : offset l=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have z := hw.2 r l
  rw [e,← Nat.add_assoc] at z
  exact z

def cost (b k t : ℕ) := t*cellSize k+t*(time b k+1)

theorem turn (ha : Frozen Γ a) (ht : Frozen Γ t)
    (hk : Frozen Γ k) (hl : Frozen Γ (fun x => 2^k x))
    (hs : Wide Γ (fun x => 2^((b+1)*2^k x))) (h : Gather Γ a M) :
    Work Γ (fun x => cost b (k x) (t x)) (fun x w =>
      Keeps (a x) (t x*cellSize (k x)) (Γ.mem x) w ∧ Mask w (a x) (flips (M x))) := by
  apply Work.seq (S:=fun x => t x*(time b (k x)+1)) (materialize ha ht hl h)
  intro Y Δ f p H
  have u := batch (ha.scope p) (hk.scope p) (hl.scope p) (ht p) (p.wide hs)
    (fun y => (H y).2)
  exact u.post fun y _ hw => ⟨(H y).1.trans hw.1,hw.2⟩

end BSV2.RAM.Tile
