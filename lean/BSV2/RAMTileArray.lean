import BSV2.RAMWorkTile

/-! A rectangular buffer of square tiles. Each tile has its own
scratch half. A single cursor separates flipped and unflipped tiles. -/
namespace BSV2.RAM.Tile
open Planes
variable {a k i j b t : ℕ} {m v w : Mem}

abbrev Stack (t b k : ℕ) := Fin t → Fin (2^k) → V b (2^k)

def Mask (m : Mem) (a : ℕ) (M : Stack t b k) :=
  ∀ r, Cube.Stored m (start a k r.val) (M r)

def flips (M : Stack t b k) : Stack t b k := fun r i j => M r j i

def cursor (M : Stack t b k) (i : ℕ) : Stack t b k :=
  fun r => if r.val < i then flips M r else M r

theorem start_order (a k : ℕ) (h : i<j) : start a k i+cellSize k ≤ start a k j := by
  rw [start,start,Nat.add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem Mask.left {M : Stack t b k} (h : Mask v a M)
    (hk : Keeps i j v w) (he : a+t*cellSize k ≤ i) : Mask w a M := by
  intro r
  have e := (start_order a k r.isLt).trans he
  exact stored_left (h r) ((Nat.add_le_add_left (Nat.le_add_right _ _) _).trans e) hk

theorem Mask.right {M : Stack t b k} (h : Mask v a M)
    (hk : Keeps i j v w) (he : i+j ≤ a) : Mask w a M :=
  fun r => stored_right (h r) (he.trans (Nat.le_add_right ..)) hk

def Partial (m : Mem) (a : ℕ) (M : Stack t b k) (i : ℕ) (v : Mem) :=
  Keeps a (i*cellSize k) m v ∧ Mask v a (cursor M i)

variable {M : Stack t b k}

theorem Mask.init (h : Mask m a M) : Partial m a M 0 m := by
  refine ⟨Keeps.refl _ _ _,fun r => ?_⟩
  simp only [cursor,Nat.not_lt_zero,ite_false]
  exact h r

theorem Partial.finish (h : Partial m a M t w) :
    Keeps a (t*cellSize k) m w ∧ Mask w a (flips M) := by
  refine ⟨h.1,fun r => ?_⟩
  simpa only [cursor,ite_eq_left r.isLt] using h.2 r

theorem Partial.current (h : Partial m a M i v) (hi : i<t) :
    Cube.Stored v (start a k i) (M ⟨i,hi⟩) := by
  simpa only [cursor,lt_self_iff_false,ite_false] using h.2 ⟨i,hi⟩

theorem Partial.next (h : Partial m a M i v) (hi : i<t) (hk : Keeps (start a k i) (cellSize k) v w)
    (hr : Cube.Stored w (start a k i) (flips M ⟨i,hi⟩)) :
    Partial m a M (i+1) w := by
  refine ⟨by rw [Nat.succ_mul]; exact h.1.adjacent hk,fun r => ?_⟩
  have u := h.2 r
  rcases lt_trichotomy r.val i with hl|he|hg
  · simp only [cursor,hl,hl.trans (Nat.lt_succ_self _),ite_true] at u ⊢
    exact stored_left u ((Nat.add_le_add_left (Nat.le_add_right _ _) _).trans
      (start_order a k hl)) hk
  · have eq : r = ⟨i,hi⟩ := Fin.ext he
    rw [eq,cursor,ite_eq_left (Nat.lt_succ_self _)]
    exact hr
  · simp only [cursor,not_lt.mpr hg.le,not_lt.mpr (show i+1≤r.val from hg),ite_false] at u ⊢
    exact stored_right u (start_order a k hg) hk

end BSV2.RAM.Tile
