import Std

/-! Local ingredients of the two-sided alignment. This file has no sorting-time assumption. -/
namespace WindowAlignment

/-- Smooth part abstracted by multiplicativity and its greatest-divisor property. -/
structure Smooth where
  part : Nat → Nat
  mult : ∀ x y, part (x*y) = part x * part y
  greatest : ∀ d q, 0 < q → (d ∣ part q ↔ d ∣ q ∧ part d = d)

theorem divides_self (S : Smooth) {x : Nat} (hx : 0 < x) : S.part x ∣ x :=
  ((S.greatest (S.part x) x hx).mp (Nat.dvd_refl _)).1

theorem on_own_part (S : Smooth) {x : Nat} (hx : 0 < x) :
    S.part (S.part x) = S.part x :=
  ((S.greatest (S.part x) x hx).mp (Nat.dvd_refl _)).2

theorem complementary_filter (S : Smooth) (e s : Nat) (he : 0 < e) (hs : 0 < s) :
    S.part (e*s) ∣ s ↔ S.part e = 1 := by
  constructor
  · intro h
    have hself := on_own_part S (Nat.mul_pos he hs)
    have h1 := (S.greatest (S.part (e*s)) s hs).mpr ⟨h, hself⟩
    rw [S.mult] at h1
    have h2 : 0 < S.part s := Nat.pos_of_dvd_of_pos (divides_self S hs) hs
    have h3 : S.part e * S.part s ∣ 1 * S.part s := by rw [Nat.one_mul]; exact h1
    exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_right h2 h3)
  · intro h
    rw [S.mult, h, Nat.one_mul]
    exact divides_self S hs

theorem row_bounds (e s l r : Nat) (hs : 0 < s) (hl : 0 < l) (hr : 0 < r) :
    (e*s+r-1)/r ≤ s ∧ s ≤ e*s/l ↔ l ≤ e ∧ e ≤ r := by
  rw [Nat.div_le_iff_le_mul hr, Nat.le_div_iff_mul_le hl]
  constructor
  · rintro ⟨h1,h2⟩
    have h3 : e*s ≤ s*r := by omega
    constructor
    · rw [Nat.mul_comm s] at h2
      exact Nat.le_of_mul_le_mul_right h2 hs
    · rw [Nat.mul_comm s] at h3
      exact Nat.le_of_mul_le_mul_right h3 hs
  · rintro ⟨h1,h2⟩
    have hu := Nat.mul_le_mul_right s h2
    have hv := Nat.mul_le_mul_right s h1
    rw [Nat.mul_comm s, Nat.mul_comm s l]
    omega

/-- The short test on one side is equivalent to the existence of the other row.
The window and total prime-weight tests are common to both sides and do not occur here. -/
theorem candidate_rule (T Z : Smooth) (nested : ∀ u, Z.part (T.part u) = Z.part u)
    (q s l r : Nat) (hq : 0 < q) (hs : 0 < s) (hl : 0 < l) (hr : 0 < r) :
    (s ∣ T.part q ∧ Z.part (T.part q) ∣ s ∧ (q+r-1)/r ≤ s ∧ s ≤ q/l) ↔
    (∃ e, q=e*s ∧ T.part s=s ∧ Z.part e=1 ∧ l ≤ e ∧ e ≤ r) := by
  rw [T.greatest s q hq, nested]
  constructor
  · rintro ⟨⟨⟨e,h⟩,ht⟩, hz, hb⟩
    rw [Nat.mul_comm] at h
    have he : 0 < e := by
      by_cases hzero : e=0
      · rw [hzero, Nat.zero_mul] at h; omega
      · omega
    rw [h] at hz hb
    exact ⟨e, h, ht, (complementary_filter Z e s he hs).mp hz,
           (row_bounds e s l r hs hl hr).mp hb⟩
  · rintro ⟨e,rfl,ht,hz,hb⟩
    have he : 0 < e := Nat.lt_of_lt_of_le hl hb.1
    exact ⟨⟨Nat.dvd_mul_left _ _,ht⟩, (complementary_filter Z e s he hs).mpr hz,
           (row_bounds e s l r hs hl hr).mpr hb⟩


structure Candidate where
  z : Nat
  e : Nat
  s : Nat

def Valid (n w a : Nat) (x : Candidate) : Prop :=
  x.z ≤ a ∧ x.e ≤ a ∧ n-w < x.z * x.e * x.s ∧ x.z * x.e * x.s ≤ n

theorem strict_reverse (n w a : Nat) (h : a*w < n-w) (x y : Candidate)
    (hx : Valid n w a x) (hy : Valid n w a y) (hs : x.s=y.s)
    (hz : x.z < y.z) : y.e < x.e := by
  rcases hx with ⟨hxa,_,hl,_⟩
  rcases hy with ⟨_,_,_,hu⟩
  have hgap : w < x.e*x.s := by
    by_cases sm : x.e*x.s ≤ w
    · have bound := Nat.mul_le_mul hxa sm
      rw [← Nat.mul_assoc] at bound
      omega
    · omega
  have hmul := Nat.mul_le_mul_right x.s (Nat.mul_le_mul_right x.e
      (show x.z + 1 ≤ y.z by omega))
  rw [Nat.succ_mul, Nat.add_mul] at hmul
  rw [← hs] at hu
  by_cases hle : x.e ≤ y.e
  · have hb := Nat.mul_le_mul_right x.s (Nat.mul_le_mul_left y.z hle)
    omega
  · omega

def flip (x : Candidate) : Candidate := ⟨x.e, x.z, x.s⟩

theorem flip_valid (n w a : Nat) (x : Candidate) (hx : Valid n w a x) :
    Valid n w a (flip x) := by
  unfold Valid at *
  simp only [flip, Nat.mul_comm x.e x.z]
  exact ⟨hx.2.1,hx.1,hx.2.2⟩

def byFirst (x y : Candidate) : Prop := x.s < y.s ∨ x.s=y.s ∧ x.z<y.z
def bySecond (x y : Candidate) : Prop := x.s < y.s ∨ x.s=y.s ∧ y.e<x.e

/-- Two stable streams of the same candidates agree strictly term by term. -/
theorem aligned (n w a : Nat) (h : a*w < n-w)
    (xs ys : List Candidate) (same : xs.Perm ys) (legal : ∀ x ∈ ys, Valid n w a x)
    (xord : xs.Pairwise byFirst) (yord : ys.Pairwise bySecond) : xs=ys := by
  have ys_first : ys.Pairwise byFirst := by
    apply List.Pairwise.imp_of_mem _ yord
    intro s t hs ht hst
    rcases hst with hlt | ⟨heq,hlt⟩
    · exact Or.inl hlt
    · have rev := strict_reverse n w a h (flip t) (flip s)
        (flip_valid _ _ _ _ (legal t ht)) (flip_valid _ _ _ _ (legal s hs)) heq.symm hlt
      exact Or.inr ⟨heq,rev⟩
  apply List.Perm.eq_of_pairwise _ xord ys_first same
  intro x y _ _ xy yx
  unfold byFirst at xy yx
  omega

end WindowAlignment
