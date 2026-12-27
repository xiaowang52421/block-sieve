import BSV2.LunaSpaceDirectoryWalk

/-! Appending a record preserves every bounded read and the surrounding memory. -/
namespace BSV2.RAM.Directory
noncomputable section
variable {B w t n x y : ℕ} {z v m m' : Mem}

private theorem old_room {j : ℕ} (hj : j ≤ n) :
    block w t j + 2 + w ≤ block w t (n+1) := by
  have h := block_mono w t (Nat.succ_le_succ hj)
  rw [block_succ w t j] at h
  exact h

theorem State.append (s : State B w t n z v m) (ha : Appended w t n x y m m')
    (hb : B < 2^w) (hx : x ≤ B) (hy : y ≤ B) :
    State B w t (n+1) z (write v x y) m' := by
  classical
  refine ⟨⟨ha.head,?_,?_,?_⟩,?_,?_⟩
  · intro j hj
    by_cases he : j = n+1
    · subst j
      exact ha.key.le.trans hx
    · have hj' : j ≤ n := by omega
      have ht := base_lt_block w t j
      have hl := old_room (w:=w) (t:=t) hj'
      rw [ha.old ht (by omega)]
      exact s.key j hj'
  · intro j hj
    by_cases he : j = n+1
    · subst j
      rw [ha.value]
      exact hy
    · have hj' : j ≤ n := by omega
      have ht := base_lt_block w t j
      have hl := old_room (w:=w) (t:=t) hj'
      rw [ha.old (show t < block w t j+1 by omega) (by omega)]
      exact s.value j hj'
  · intro j hj i hi
    by_cases he : j = n+1
    · subst j
      rw [ha.link i hi]
      exact (s.toLayout.other_le x hi).trans (by omega)
    · have hj' : j ≤ n := by omega
      have ht := base_lt_block w t j
      have hl := old_room (w:=w) (t:=t) hj'
      rw [ha.old (show t < block w t j+2+i by omega) (by omega)]
      exact (s.link j hj' i hi).trans (by omega)
  · intro q hq
    by_cases hp : ∀ k < w, bit q k = bit x k
    · have he : q = x := eq_of_bits (hq.trans_lt hb) (hx.trans_lt hb) hp
      subst q
      have hw : walk w t m' x w = n+1 := by
        rw [ha.walk_append s.toLayout x w le_rfl,ite_eq_left (fun _ _ => rfl)]
      change m' (block w t (walk w t m' x w)+1) = write v x y x
      rw [hw,ha.value]
      simp only [write,↓reduceIte]
    · have hne : q ≠ x := fun he => hp (by subst q; exact fun _ _ => rfl)
      have hw : walk w t m' q w = walk w t m q w := by
        rw [ha.walk_append s.toLayout q w le_rfl,ite_eq_right hp]
      have hj := s.toLayout.walk_le q (le_refl w)
      have ht := base_lt_block w t (walk w t m q w)
      have hl := old_room (w:=w) (t:=t) hj
      change m' (block w t (walk w t m' q w)+1) = write v x y q
      rw [hw,ha.old (show t < block w t (walk w t m q w)+1 by omega) (by omega)]
      change readAt w t m q = write v x y q
      rw [s.reads q hq]
      simp only [write,hne,↓reduceIte]
  · intro a h
    have ht := base_lt_block w t (n+1+1)
    have hne : a ≠ t := by rcases h with h|h <;> omega
    have he := ha.keep a hne (by
      rcases h with h|h
      · exact Or.inl (h.trans (base_lt_block w t (n+1)))
      · exact Or.inr h)
    rw [he]
    apply s.keeps
    rcases h with h|h
    · exact Or.inl h
    · exact Or.inr ((block_mono w t (by omega : n+1 ≤ n+2)).trans h)

end
end BSV2.RAM.Directory
