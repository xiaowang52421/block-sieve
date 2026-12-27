import BSV2.DirectoryBasic

/-! Only the initialized prefix can affect a traversal. Appending records and writing a disjoint output cannot disturb it. -/
namespace BSV2.RAM.Directory
open Trace

variable {w t B n i j : ℕ} {m m' : Mem}

theorem fields_lt (h : j ≤ n) :
    block w t j + 2 + w ≤ block w t (n+1) := by
  rw [← block_succ]
  exact block_mono w t (Nat.succ_le_succ h)

theorem Layout.keep (h : Layout B w t n m)
    (e : ∀ a, t ≤ a → a < block w t (n+1) → m' a = m a) :
    Layout B w t n m' := by
  refine ⟨(e _ le_rfl (base_lt_block ..)).trans h.head,?_,?_,?_⟩
  · intro j hj
    have u := fields_lt (w:=w) (t:=t) hj
    rw [e _ (base_lt_block ..).le (by omega)]
    exact h.key j hj
  · intro j hj
    have u := fields_lt (w:=w) (t:=t) hj
    have l := base_lt_block w t j
    rw [e _ (by omega) (by omega)]
    exact h.value j hj
  · intro j hj i hi
    have u := fields_lt (w:=w) (t:=t) hj
    have l := base_lt_block w t j
    rw [e _ (by omega) (by omega)]
    exact h.link j hj i hi

theorem child_eq (e : ∀ a, t ≤ a → a < block w t (n+1) → m' a = m a)
    (hj : j ≤ n) (hi : i < w) (v : ℕ) :
    child w t m' j i v = child w t m j i v := by
  have u := fields_lt (w:=w) (t:=t) hj
  have l := base_lt_block w t j
  unfold child
  rw [e _ l.le (by omega), e _ (by omega) (by omega)]

theorem Layout.walk_eq (h : Layout B w t n m)
    (e : ∀ a, t ≤ a → a < block w t (n+1) → m' a = m a) (x : ℕ) (hi : i ≤ w) :
    walk w t m' x i = walk w t m x i := by
  induction i with
  | zero => exact e t le_rfl (base_lt_block ..)
  | succ i ih =>
    rw [walk,walk,ih (by omega)]
    exact child_eq e (h.walk_le _ (by omega)) hi _

theorem Layout.other_eq (h : Layout B w t n m)
    (e : ∀ a, t ≤ a → a < block w t (n+1) → m' a = m a) (x : ℕ) (hi : i < w) :
    other w t m' x i = other w t m x i := by
  unfold other
  rw [h.walk_eq e x hi.le]
  exact child_eq e (h.walk_le _ hi.le) hi _

theorem Layout.readAt_eq (h : Layout B w t n m)
    (e : ∀ a, t ≤ a → a < block w t (n+1) → m' a = m a) (x : ℕ) :
    readAt w t m' x = readAt w t m x := by
  have u := fields_lt (w:=w) (t:=t) (h.walk_le x le_rfl)
  have l := base_lt_block w t (walk w t m x w)
  unfold readAt
  rw [h.walk_eq e x le_rfl]
  exact e _ (by omega) (by omega)

end BSV2.RAM.Directory
