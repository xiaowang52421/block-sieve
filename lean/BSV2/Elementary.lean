import BSV2.Pivot

/-! Normalize a unit shear and move it to any specified ordered pair. -/
namespace BSV2.Kernel
open Matrix Appendix
variable {R X Y : Type} [CommRing R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {α : ℝ} {M N : Matrix X X R} {a b : R} {j i : X}

theorem normalized (hne : j ≠ i) (hab : a*b=1) :
    scale j b * elementary j i a * scale j a = elementary j i (1:R) := by
  ext r s
  rw [scale,scale,mul_diagonal,diagonal_mul]
  simp only [elementary,of_apply]
  by_cases hr : r=j
  · subst r
    by_cases hs : s=j
    · subst s; simp [hne,mul_comm b,hab]
    · simp [Ne.symm hs,hs,mul_comm b,hab]
  · by_cases hs : s=j
    · subst s; simp [hr]
    · simp [hr,hs]

theorem normalize (hα : 0 ≤ α) (hne : j ≠ i) (h : Efficient α (elementary j i a))
    (hu : IsUnit a) : Efficient α (elementary j i (1:R)) := by
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  rw [← normalized hne hb]
  exact ((scale_cost hα j _).mul h).mul (scale_cost hα j _)

theorem synthesize (hα : 0 ≤ α) (hM : Efficient α M) (hN : Efficient α N)
    (hm : M*N=1) (hne : j ≠ i) (hi : M i i = 0) (hj : IsUnit (M j i)) (hn : IsUnit (N i i))
    (ha : IsUnit a) (ha' : IsUnit (a-1)) :
    Efficient α (elementary j i (1:R)) := by
  obtain ⟨b,hb⟩ := ha.exists_right_inv
  have hP := hM.spike_cost hN hα i a
  have hQ := hM.spike_cost hN hα i b
  have hU := hP.spike_cost hQ hα i b
  have hV := hP.spike_cost hQ hα i a
  have h := (hU.spike_cost hV hα j a).mul (scale_cost hα j b)
  have he := isolated hne hb hm hi
  dsimp only at he
  rw [he] at h
  exact normalize hα hne h (((ha'.pow 3).mul hj).mul hn)

theorem rename_shear (h : Efficient α (elementary j i a)) (f : Y ≃ X)
    {j' i' : Y} (hj : f j'=j) (hi : f i'=i) :
    Efficient α (elementary j' i' a) := by
  subst j i
  have he : (elementary (f j') (f i') a).submatrix f f = elementary j' i' a := by
    ext r s
    simp only [submatrix_apply,elementary,of_apply,f.injective.eq_iff]
  rw [← he]
  exact h.reindex f f

theorem relocate (h : Efficient α (elementary j i a)) (hne : j ≠ i)
    {j' i' : X} (h' : j' ≠ i') : Efficient α (elementary j' i' a) := by
  let f := Equiv.swap j' j
  have he : f j'=j := Equiv.swap_apply_left _ _
  have hv : j ≠ f i' := fun hu => h' (f.injective (he.trans hu))
  exact rename_shear h (f.trans (Equiv.swap (f i') i))
    (by rw [Equiv.trans_apply,he,Equiv.swap_apply_of_ne_of_ne hv hne])
    (Equiv.swap_apply_left _ _)

theorem add_wire (hα : 0 ≤ α) (h : Efficient α (elementary j i a)) :
    Efficient α (elementary (some j) (some i) a) := by
  have he : padded (elementary j i a) = elementary (some j) (some i) a := by
    ext r s
    cases r <;> cases s <;> simp [elementary,padded]
  rw [← he]
  exact h.pad hα

end BSV2.Kernel
