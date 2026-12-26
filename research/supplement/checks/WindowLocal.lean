import Std

/-!
Local certificates for the short-window supplement. No probability estimate,
asymptotic resource claim or external matrix algorithm is formalized here.
-/

namespace WindowLocal

def Hit (n W z e s : Nat) : Prop :=
  n < z * e * s + W ∧ z * e * s ≤ n

/-- Two true window points with identical two other coordinates are equal. -/
theorem fixed_column (n W c x y : Nat) (hc : W ≤ c)
    (hx : n < x*c + W ∧ x*c ≤ n) (hy : n < y*c + W ∧ y*c ≤ n) :
    x = y := by
  by_cases h : x < y
  · have hs := Nat.mul_le_mul_right c (show x+1 ≤ y by omega)
    rw [Nat.add_mul, Nat.one_mul] at hs
    omega
  by_cases h' : y < x
  · have hs := Nat.mul_le_mul_right c (show y+1 ≤ x by omega)
    rw [Nat.add_mul, Nat.one_mul] at hs
    omega
  omega

/-- The margin required for both ordered streams in Y2. -/
theorem window_gap (n W A z e s : Nat)
    (sep : A * W + W ≤ n) (hz : z ≤ A) (he : e ≤ A)
    (h : Hit n W z e s) : W < z*s ∧ W < e*s := by
  constructor
  · apply Classical.byContradiction
    intro bad
    have hu := Nat.mul_le_mul (show z*s ≤ W by omega) he
    rw [Nat.mul_right_comm, Nat.mul_comm W A] at hu
    unfold Hit at h
    omega
  · apply Classical.byContradiction
    intro bad
    have hu := Nat.mul_le_mul hz (show e*s ≤ W by omega)
    rw [← Nat.mul_assoc] at hu
    unfold Hit at h
    omega

theorem same_left (n W A z e f s : Nat)
    (sep : A * W + W ≤ n) (hz : z ≤ A) (he : e ≤ A)
    (h : Hit n W z e s) (k : Hit n W z f s) : e = f := by
  have gap := (window_gap n W A z e s sep hz he h).1
  apply fixed_column n W (z*s) e f (Nat.le_of_lt gap)
  · rw [← Nat.mul_assoc, Nat.mul_comm e z]
    exact h
  · rw [← Nat.mul_assoc, Nat.mul_comm f z]
    exact k

theorem reversed_order (n W A z e z' e' s : Nat)
    (sep : A * W + W ≤ n) (hz : z ≤ A) (he : e ≤ A)
    (h : Hit n W z e s) (k : Hit n W z' e' s)
    (ord : z < z') : e' < e := by
  have hgap := (window_gap n W A z e s sep hz he h).2
  apply Classical.byContradiction
  intro bad
  have hstep := Nat.mul_le_mul_right s
    (Nat.mul_le_mul (show z+1 ≤ z' by omega) (show e ≤ e' by omega))
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at hstep
  unfold Hit at h k
  omega

/-- The Y2 pairing follows from membership and reversed row directions. -/
structure Row where
  z : Nat
  e : Nat
  s : Nat
  deriving DecidableEq

def InBox (n W A : Nat) (u : Row) : Prop :=
  u.z ≤ A ∧ u.e ≤ A ∧ Hit n W u.z u.e u.s

def LeftOrder (a b : Row) : Prop :=
  a.s < b.s ∨ a.s = b.s ∧ a.z < b.z

def RightOrder (a b : Row) : Prop :=
  a.s < b.s ∨ a.s = b.s ∧ b.e < a.e

theorem order_equiv (n W A : Nat) (sep : A * W + W ≤ n)
    (u v : Row) (hu : InBox n W A u) (hv : InBox n W A v) :
    LeftOrder u v ↔ RightOrder u v := by
  unfold LeftOrder RightOrder
  rcases hu with ⟨hu1, hu2, huv⟩
  rcases hv with ⟨hv1, hv2, hvu⟩
  by_cases eq : u.s = v.s
  · rw [← eq] at hvu
    simp only [eq, Nat.lt_irrefl, false_or, true_and]
    constructor
    · exact reversed_order n W A u.z u.e v.z v.e u.s sep hu1 hu2 huv hvu
    · intro lt
      by_cases h : u.z = v.z
      · rw [← h] at hvu
        have bad := same_left n W A u.z u.e v.e u.s sep hu1 hu2 huv hvu
        omega
      by_cases h' : v.z < u.z
      · have bad := reversed_order n W A v.z v.e u.z u.e u.s sep hv1 hv2 hvu huv h'
        omega
      omega
  · simp [eq]

/-- A reusable statement about the two sorted lists, with no appeal to
    stability of a black-box implementation. -/
theorem sorted_unique (as bs : List Row)
    (ha : as.Pairwise LeftOrder) (hb : bs.Pairwise LeftOrder)
    (same : ∀ u, u ∈ as ↔ u ∈ bs) : as = bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs => have bad := same b; simp at bad
  | cons a as ih =>
    cases bs with
    | nil => have bad := same a; simp at bad
    | cons b bs =>
      rw [List.pairwise_cons] at ha hb
      have h : a = b := by
        apply Classical.byContradiction
        intro no
        have ma : a ∈ bs := by
          have t := (same a).mp (by simp)
          simpa [no] using t
        have mb : b ∈ as := by
          have t := (same b).mpr (by simp)
          simpa [Ne.symm no] using t
        have ab := ha.1 b mb
        have ba := hb.1 a ma
        unfold LeftOrder at ab ba
        omega
      subst b
      congr 1
      apply ih _ ha.2 hb.2
      intro u
      by_cases ne : u = a
      · subst u
        have h1 : a ∉ as := by
          intro t
          have bad := ha.1 _ t
          simp [LeftOrder] at bad
        have h2 : a ∉ bs := by
          intro t
          have bad := hb.1 _ t
          simp [LeftOrder] at bad
        simp [h1, h2]
      · simpa [ne] using same u

theorem aligned (n W A : Nat) (sep : A*W + W ≤ n)
    (as bs : List Row)
    (hb : ∀ u ∈ bs, InBox n W A u)
    (sa : as.Pairwise LeftOrder) (sb : bs.Pairwise RightOrder)
    (same : ∀ u, u ∈ as ↔ u ∈ bs) : as = bs := by
  apply sorted_unique as bs sa _ same
  exact sb.imp_of_mem fun {a b} h1 h2 h =>
    (order_equiv n W A sep a b (hb _ h1) (hb _ h2)).mpr h

end WindowLocal

namespace WindowLocal

/-- The child address really is a contiguous shift (M6). -/
theorem child_slot (Q i d : Nat) (hd : 0 < d) (hits : d ∣ Q+i) :
    (Q+i)/d = (Q+d-1)/d + i/d := by
  obtain ⟨k, hk⟩ := hits
  have hi := Nat.div_add_mod i d
  have hr := Nat.mod_lt i hd
  have e : (d*(i/d)+(Q+d-1))/d = k := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm k d]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k d]
      omega
  rw [Nat.mul_add_div hd] at e
  rw [hk, Nat.mul_div_right k hd]
  omega

theorem child_no_collision (Q i j d : Nat) (hd : 0 < d)
    (a : d ∣ Q+i) (b : d ∣ Q+j) (same : i/d = j/d) : i=j := by
  have x := child_slot Q i d hd a
  have y := child_slot Q j d hd b
  have h : (Q+i)/d = (Q+j)/d := by omega
  have eq := congrArg (fun k => d*k) h
  change d*((Q+i)/d)=d*((Q+j)/d) at eq
  rw [Nat.mul_div_cancel' a, Nat.mul_div_cancel' b] at eq
  omega

/-- High address bits can be obtained before dividing by d (X3). -/
theorem high_address (q d B : Nat) : q/d/B = q/B/d := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- The two exact possibilities when the same row header is reused. -/
theorem header_no_carry (q i B : Nat) (h : q%B+i < B) :
    (q+i)/B = q/B := by
  have eq := Nat.div_add_mod' q B
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

theorem header_one_carry (q i B : Nat) (h : B ≤ q%B+i) (hi : i < B) :
    (q+i)/B = q/B + 1 := by
  have eq := Nat.div_add_mod' q B
  have rem := Nat.mod_lt q (show 0 < B by omega)
  apply Nat.div_eq_of_lt_le
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega

/-- The complete residue is determined by the header, even for an even d. -/
theorem low_address (y d M : Nat) (hd : 0 < d) :
    ((d*y) % (d*M)) / d = y % M := by
  rw [Nat.mul_mod_mul_left, Nat.mul_div_right _ hd]

/-- Rescaling in the weighted count does not change whether a packet
    belongs to one of the two retained tails. -/
theorem inherited_tails (p a j k h : Nat)
    (ha : a ≤ p) (hj : j ≤ k)
    (tail : a+j ≤ h ∨ (p+k)-(a+j) ≤ h) : a ≤ h ∨ p-a ≤ h := by
  omega

theorem low_tail (a q rest top threshold : Nat)
    (eq : q=a+rest) (h : q ≤ top) (need : threshold ≤ rest) :
    a ≤ top-threshold := by omega

theorem high_tail (full x w z d rem top threshold : Nat)
    (h1 : full=z+w) (h2 : w=d+rem) (h3 : x=z+d)
    (cap : full ≤ top) (need : threshold ≤ x) : rem ≤ top-threshold := by omega

/-- K1: a precomputed packet for a maximal divisor can have no other
    admissible multiple as its index. -/
theorem maximal_divisor (x q a m : Nat) (hx : 0 < x)
    (rough : ∀ b, b ∣ q → 1 < b → m < x*b)
    (hxa : x ∣ a) (had : a ∣ x*q) (hcap : a ≤ m) (hm : 0 < a) :
    a = x := by
  obtain ⟨b, hb⟩ := hxa
  subst a
  have hbq : b ∣ q := by
    obtain ⟨v, hv⟩ := had
    refine ⟨v, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hx
    rw [← Nat.mul_assoc]
    exact hv
  by_cases h : 1 < b
  · have contradiction := rough b hbq h
    omega
  have hb : b = 1 := by
    by_cases h0 : b = 0
    · simp [h0] at hm
    omega
  simp [hb]

/-- Budget and load bounds only; no tail probability is assumed. -/
theorem two_incoming (x y cap : Nat) (hx : x ≤ cap) (hy : y ≤ cap) :
    x+y ≤ 2*cap := by omega

theorem controlled_record_cost (g v t sigma : Rat)
    (hs : 0 ≤ sigma) (hb : t+10*sigma < 1-g-v)
    (hc : t+10*sigma < 6/5-2*g) (hg : g < 3/5)
    (ht : t+10*sigma < 1/20) :
    t+g+v+sigma < 1 ∧ t+2*g+2*sigma-1/5 < 1 ∧ t+3/10+g+2*sigma < 1 := by
  grind

theorem variable_bundle_cost (g t sigma kappa : Rat)
    (hk : 8*kappa=1-g) (hs : 0 ≤ sigma) (hg : g < 1)
    (hb : t+10*sigma < kappa/2) :
    t+2*kappa+g+2*sigma < 1 := by grind

end WindowLocal


