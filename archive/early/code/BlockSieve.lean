import Std

/-!
  Finite facts for the block-sieve convolution paper. Lean 4.36.0, Std only.
  Ordered quotient positions in the delay estimates start at zero.
  This file formalizes the arithmetic and routing lemmas, not the external
  spectral, analytic or circuit lower-bound theorems.
-/
namespace BlockSieve

/-- Positive endpoint of a floor-quotient block. -/
def Endpoint (n x : Nat) : Prop := 0 < x ∧ ∃ k, 0 < k ∧ n / k = x

theorem triple_div (n a : Nat) (ha : 0 < a) (han : a ≤ n) :
    n / (n / (n / a)) = n / a := by
  have hb := Nat.div_pos han ha
  have h : a ≤ n / (n / a) := (Nat.le_div_iff_mul_le hb).mpr (Nat.mul_div_le n a)
  apply Nat.le_antisymm (Nat.div_le_div_left h ha)
  apply (Nat.le_div_iff_mul_le (Nat.lt_of_lt_of_le ha h)).mpr
  exact Nat.mul_div_le n (n / a)

theorem dual_involution {n x : Nat} (h : Endpoint n x) :
    n / (n / x) = x := by
  obtain ⟨hx, k, hk, rfl⟩ := h
  have hkn : k ≤ n := by
    by_cases he : k ≤ n
    · exact he
    · have := Nat.div_eq_of_lt (Nat.lt_of_not_ge he)
      omega
  exact triple_div n k hk hkn

theorem endpoint_mul {n x x' y : Nat} (h : n / x = n / x') :
    n / (x * y) = n / (x' * y) := by
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

theorem endpoint_threshold {n x x' y z : Nat}
    (hx : 0 < x) (hx' : 0 < x') (hy : 0 < y) (h : n / x = n / x') :
    z * (x * y) ≤ n ↔ z * (x' * y) ≤ n := by
  rw [← Nat.le_div_iff_mul_le (Nat.mul_pos hx hy),
      ← Nat.le_div_iff_mul_le (Nat.mul_pos hx' hy), endpoint_mul h]

/-- In a maximal triple the largest coordinate fills its entire available range. -/
theorem maximal_corner {n x y z : Nat} (hx : 0 < x) (hy : 0 < y)
    (hxz : x ≤ z) (hyz : y ≤ z) (hz : z = n / (x*y)) :
    z * (x*y) ≤ n ∧ n < (z+1) * (x*y) ∧
    n < z * ((x+1)*y) ∧ n < z * (x*(y+1)) := by
  have h : n < (z+1) * (x*y) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos hx hy)).mp (by omega)
  have h1 := Nat.mul_le_mul_right y hxz
  have h2 := Nat.mul_le_mul_left x hyz
  rw [Nat.mul_comm x z] at h2
  refine ⟨(Nat.le_div_iff_mul_le (Nat.mul_pos hx hy)).mp (by omega), h, ?_, ?_⟩
  · rw [Nat.add_mul z 1, Nat.one_mul] at h
    rw [Nat.add_mul x 1, Nat.one_mul, Nat.mul_add]
    omega
  · rw [Nat.add_mul z 1, Nat.one_mul] at h
    rw [Nat.mul_add x y 1, Nat.mul_one, Nat.mul_add]
    omega

/-- Sum over 0, ..., length-1. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => total f m + f m

theorem total_add (f g : Nat → Nat) (m : Nat) :
    total (fun i => f i + g i) m = total f m + total g m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [total, ih]; omega

theorem total_cut (a d : Nat) :
    total (fun i => if i < a then 1 else 0) d = min a d := by
  induction d with
  | zero => simp [total]
  | succ d ih => rw [total, ih]; split <;> omega

/-- Counts the k >= 0 with (i+1) * 2^k <= a. The fuel suffices when fuel >= a. -/
def level : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, a, i => (if i < a then 1 else 0) + level k (a/2) i

theorem level_sum (k a d : Nat) : total (level k a) d ≤ 2*a := by
  induction k generalizing a with
  | zero =>
    have : total (level 0 a) d = 0 := by
      induction d with
      | zero => rfl
      | succ d ih => rw [total, ih]; rfl
    omega
  | succ k ih =>
    change total (fun i => (if i < a then 1 else 0) + level k (a/2) i) d ≤ 2*a
    rw [total_add, total_cut]
    have := ih (a/2)
    omega

theorem level_cover (k a i : Nat) (hk : a ≤ k) :
    a+1 ≤ (i+1) * 2 ^ level k a i := by
  induction k generalizing a with
  | zero =>
    simp only [level, Nat.pow_zero, Nat.mul_one]
    omega
  | succ k ih =>
    by_cases hi : i < a
    · have hit := ih (a/2) (by omega)
      rw [level, ite_eq_left hi, Nat.add_comm 1, Nat.pow_succ, ← Nat.mul_assoc]
      omega
    · have hp := Nat.le_mul_of_pos_right (i+1) (Nat.pow_pos (by decide : 0 < 2)
          (n := level (k+1) a i))
      omega

def delay (d i : Nat) := 1 + 2 * level d (d-1) i

theorem delay_sum (d : Nat) : total (delay d) d ≤ 5*d := by
  have h (m : Nat) : total (delay d) m = m + 2 * total (level d (d-1)) m := by
    induction m with
    | zero => simp [total]
    | succ m ih => rw [total, total, ih, delay]; omega
  rw [h]
  have := level_sum d (d-1) d
  omega

/-- Two input lists and one output list cost at most 15d delays. -/
theorem oracle_cost (d : Nat) : 3 * total (delay d) d ≤ 15*d := by
  have := delay_sum d
  omega

/-- j and i are zero-based positions of t and x. For one summand
    of the derivative x=floor(n/(ty)), hence (i+1)(j+1)y <= n. -/
theorem route_bound {d i j y : Nat} (h : ((i+1)*(j+1))*y ≤ d*d) :
    y ≤ 2 ^ (level d (d-1) i + level d (d-1) j) := by
  have hi : d ≤ (i+1) * 2 ^ level d (d-1) i := by
    have := level_cover d (d-1) i (by omega)
    omega
  have hj : d ≤ (j+1) * 2 ^ level d (d-1) j := by
    have := level_cover d (d-1) j (by omega)
    omega
  have hp := Nat.le_trans h (Nat.mul_le_mul hi hj)
  apply Nat.le_of_mul_le_mul_left (c := (i+1)*(j+1)) _ (Nat.mul_pos (by omega) (by omega))
  rw [Nat.pow_add]
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hp

theorem route_from_quotient {n d i j t x y : Nat} (hn : n ≤ d*d)
    (hi : i+1 ≤ x) (hj : j+1 ≤ t) (hx : x = n / (t*y)) :
    ((i+1)*(j+1))*y ≤ d*d := by
  have h := Nat.mul_le_mul_right y (Nat.mul_le_mul hi hj)
  rw [Nat.mul_assoc x t y, hx] at h
  exact Nat.le_trans h (Nat.le_trans (Nat.div_mul_le_self n (t*y)) hn)

/-- A branch of cost c has weight at most 1/(2y(y+1)).
    Summing over either input list costs at most one half. -/
theorem route_weight {d i j y : Nat} (hy : 0 < y) (h : ((i+1)*(j+1))*y ≤ d*d) :
    2 * y * (y+1) ≤ 2 ^ (delay d i + delay d j) := by
  let k := level d (d-1) i + level d (d-1) j
  have hb : y ≤ 2 ^ k := route_bound h
  have he : delay d i + delay d j = 2 + (k + k) := by unfold delay k; omega
  rw [he, Nat.pow_add, Nat.pow_add]
  have h0 := Nat.mul_le_mul_left (2*y) (show y+1 ≤ y+y by omega)
  rw [Nat.mul_add (2*y) y y, Nat.mul_assoc 2 y y] at h0
  have h1 := Nat.mul_le_mul hb hb
  change 2 * y * (y+1) ≤ 4 * (2 ^ k * 2 ^ k)
  omega

/-- Telescoping Kraft estimate in integers, without rounding powers of two. -/
theorem half_budget (f : Nat → Nat) (B m : Nat)
    (h : ∀ i, i < m → 2 * (i+1) * (i+2) * f i ≤ B) :
    2 * (m+1) * total f m ≤ B * m := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    have h1 := Nat.mul_le_mul_right (m+2) (ih (fun i hi => h i (by omega)))
    have h2 := h m (by omega)
    apply Nat.le_of_mul_le_mul_right (c := m+1) _ (by omega)
    rw [total, Nat.mul_add _ (total f m) (f m), Nat.add_mul]
    have e : B * (m+1) * (m+1) = B * m * (m+2) + B := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_two]
      omega
    rw [e]
    apply Nat.add_le_add
    · change 2 * (m+2) * total f m * (m+1) ≤ B * m * (m+2)
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h1
    · change 2 * (m+2) * f m * (m+1) ≤ B
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h2

theorem joint_budget (f g : Nat → Nat) (B m : Nat)
    (h : ∀ i, i < m → 2 * (i+1) * (i+2) * f i ≤ B)
    (k : ∀ i, i < m → 2 * (i+1) * (i+2) * g i ≤ B) :
    total f m + total g m ≤ B := by
  have hf := half_budget f B m h
  have hg := half_budget g B m k
  apply Nat.le_of_mul_le_mul_left (c := 2 * (m+1)) _ (by omega)
  rw [Nat.mul_add, Nat.mul_assoc 2 (m+1) B, Nat.mul_comm (m+1) B, Nat.mul_add B m 1, Nat.mul_one]
  omega

/-- A child of a macro with a path budget B receives no more than the
    allowed share if its remaining paths use the indicated dyadic delays. -/
theorem route_share {n d i j t x y paths B : Nat} (hn : n ≤ d*d)
    (hi : i+1 ≤ x) (hj : j+1 ≤ t) (hx : x = n / (t*y)) (hy : 0 < y)
    (h : 2 ^ (delay d i + delay d j) * paths ≤ B) :
    2 * y * (y+1) * paths ≤ B :=
  Nat.le_trans (Nat.mul_le_mul_right paths
    (route_weight hy (route_from_quotient hn hi hj hx))) h

/-- Integer version of the dyadic coarsening rule, including negative labels. -/
def halfUp (a : Int) := -((-a) / 2)

theorem two_halfUp (a : Int) : 2 * halfUp a = a + a % 2 := by
  unfold halfUp
  omega

theorem refinement (a b c : Int) :
    (a + b + c ≤ 0 ∧ 0 < halfUp a + halfUp b + halfUp c) ↔
    (a + b + c ≤ 0 ∧ 0 < a + b + c + (a % 2 + b % 2 + c % 2)) := by
  unfold halfUp
  omega

theorem refinement_range (a b c : Int) (hf : a + b + c ≤ 0)
    (hc : 0 < halfUp a + halfUp b + halfUp c) :
    -2 ≤ a + b + c ∧ a + b + c ≤ 0 := by
  unfold halfUp at hc
  omega

theorem recover_residue (x y lo : Int)
    (hx : lo ≤ x ∧ x ≤ lo+8) (hy : lo ≤ y ∧ y ≤ lo+8)
    (h : x % 16 = y % 16) : x = y := by
  omega

/-- The exponent of b added by folding the product at Z^P = b. -/
theorem fold_carry (a c P : Nat) (hp : 0 < P) :
    (a+c)/P = a/P + c/P + (a%P + c%P)/P := by
  have h : a+c = (a%P + c%P) + P * (a/P + c/P) := by
    rw [Nat.mul_add]
    have ha := Nat.mod_add_div a P
    have hc := Nat.mod_add_div c P
    omega
  rw [h, Nat.add_mul_div_left _ _ hp, Nat.add_comm]

/-- W4. E k, k = 1, ..., w, is the low-layer contribution.
    This proof does not assume that the base is prime. -/
def lowRaw (b w : Nat) (E : Nat → Nat) (k : Nat) := b^(w-k) * E k

def lowMod (b w : Nat) (E : Nat → Nat) (k : Nat) :=
  b^(w-k) * (E k % (b^(k+1)))

def highQuot (b : Nat) (E : Nat → Nat) (k : Nat) := E k / b^(k+1)

def sumOne (f : Nat → Nat) (n : Nat) := total (fun i => f (i+1)) n

theorem low_decompose (b w : Nat) (E : Nat → Nat) (k : Nat) (hk : k ≤ w) :
    lowRaw b w E k = lowMod b w E k + b^(w+1) * highQuot b E k := by
  unfold lowRaw lowMod highQuot
  have h : b^(w-k)*b^(k+1) = b^(w+1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [← h, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]

theorem lows_decompose (b w : Nat) (E : Nat → Nat) (n : Nat) (hn : n ≤ w) :
    sumOne (lowRaw b w E) n =
    sumOne (lowMod b w E) n + b^(w+1) * sumOne (highQuot b E) n := by
  unfold sumOne
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, Nat.mul_add, ih (by omega), low_decompose b w E (n+1) hn]
    omega

theorem exact_digit (b w target higher D : Nat) (E : Nat → Nat) (hb : 0 < b)
    (h : D = sumOne (lowRaw b w E) w + b^w * target + b^(w+1) * higher) :
    (D - sumOne (lowMod b w E) w) / b^w % b = target % b := by
  let d := sumOne (lowMod b w E) w
  let H := sumOne (highQuot b E) w + higher
  have h' : D = d + b^w * (target + b * H) := by
    unfold d H
    rw [h, lows_decompose b w E w (by omega), Nat.pow_succ, Nat.mul_add (b^w),
        ← Nat.mul_assoc (b^w) b, Nat.mul_add (b^w * b)]
    omega
  rw [h', Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (Nat.pow_pos hb),
      Nat.add_mul_mod_self_left]

/-- Two divisors separated by a gap X give different quotients if A*B <= n*X. -/
theorem floor_gap {n A B X : Nat} (ha : 0 < A) (hg : A+X ≤ B) (hm : A*B ≤ n*X) :
    n/B < n/A := by
  have hb : 0 < B := by omega
  apply (Nat.le_div_iff_mul_le ha).mpr
  apply Nat.le_of_mul_le_mul_right (c := B) _ hb
  have h1 := Nat.mul_le_mul_right A (Nat.div_mul_le_self n B)
  have h2 := Nat.mul_le_mul_left n hg
  rw [Nat.mul_add] at h2
  rw [Nat.succ_mul, Nat.add_mul, Nat.mul_right_comm (n/B) A B]
  exact Nat.le_trans (Nat.add_le_add h1 hm) h2

theorem denominator_margin {x x' t t' X B T : Nat}
    (hxx : x < x') (hx : x ≤ 2*X) (ht : t ≤ t'+B)
    (ht' : T ≤ t') (hb : 2*X*B+X ≤ T) : x*t + X ≤ x'*t' := by
  have h1 := Nat.mul_le_mul_left x ht
  have h2 := Nat.mul_le_mul_right B hx
  have h3 := Nat.mul_le_mul_right t' (show x+1 ≤ x' from hxx)
  rw [Nat.mul_add] at h1
  rw [Nat.succ_mul] at h3
  omega

theorem product_margin {n x x' t t' X T : Nat}
    (hx : x ≤ 2*X) (hx' : x' ≤ 2*X) (ht : t ≤ 2*T) (ht' : t' ≤ 2*T)
    (hn : 16*X*T*T ≤ n) : (x*t)*(x'*t') ≤ n*X := by
  have h : (2*X*(2*T))*(2*X*(2*T)) = 16*X*T*T*X := by
    rw [Nat.mul_mul_mul_comm 2 X 2 T, Nat.mul_mul_mul_comm 4 (X*T) 4 (X*T)]
    change 16*(X*T*(X*T)) = 16*X*T*T*X
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul hx ht) (Nat.mul_le_mul hx' ht'))
    (h ▸ Nat.mul_le_mul_right X hn)

/-- A complete block exposes X*B distinct input coordinates.
    The order hypotheses are exactly interval-width restrictions. -/
theorem quotient_injective {n x x' t t' X B T : Nat}
    (hX : 0 < X) (ha : X ≤ x) (ha' : X ≤ x') (hx : x ≤ 2*X) (hx' : x' ≤ 2*X)
    (hl : T ≤ t) (hl' : T ≤ t') (ht : t ≤ 2*T) (ht' : t' ≤ 2*T)
    (hab : t ≤ t'+B) (hba : t' ≤ t+B) (hb : 2*X*B+X ≤ T)
    (hn : 16*X*T*T ≤ n) (he : n/(x*t) = n/(x'*t')) :
    x = x' ∧ t = t' := by
  have hp : 0 < x*t := Nat.mul_pos (by omega) (by omega)
  have hp' : 0 < x'*t' := Nat.mul_pos (by omega) (by omega)
  have fm := product_margin hx hx' ht ht' hn
  have fm' := product_margin hx' hx ht' ht hn
  have hxx : x = x' := by
    by_cases e : x = x'
    · exact e
    · rcases Nat.lt_or_gt_of_ne e with h|h
      · have h0 := floor_gap hp (denominator_margin h hx hab hl' hb) fm
        omega
      · have h0 := floor_gap hp' (denominator_margin h hx' hba hl hb) fm'
        omega
  subst x'
  refine ⟨rfl, ?_⟩
  by_cases e : t = t'
  · exact e
  · rcases Nat.lt_or_gt_of_ne e with h|h
    · have hm := Nat.mul_le_mul_left x (show t+1 ≤ t' from h)
      rw [Nat.mul_succ] at hm
      have h0 := floor_gap hp (X := X) (by omega) fm
      omega
    · have hm := Nat.mul_le_mul_left x (show t'+1 ≤ t from h)
      rw [Nat.mul_succ] at hm
      have h0 := floor_gap hp' (X := X) (by omega) fm'
      omega

/-- Each radix boundary contributes either zero or one to the colour. -/
def carryAt (a b P : Nat) := (a%P + b%P)/P

theorem carryAt_small (a b P : Nat) (hp : 0 < P) : carryAt a b P ≤ 1 := by
  have ha := Nat.mod_lt a hp
  have hb := Nat.mod_lt b hp
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))

def colour (P : Nat → Nat) (r x : Nat) := total (fun i => x / P i) r
def carries (P : Nat → Nat) (r a b : Nat) := total (fun i => carryAt a b (P i)) r

theorem colour_eq (P : Nat → Nat) (a b r : Nat) (hp : ∀ i, i < r → 0 < P i) :
    colour P r (a+b) = colour P r a + colour P r b + carries P r a b ∧
    carries P r a b ≤ r := by
  unfold colour carries
  induction r with
  | zero => simp [total]
  | succ r ih =>
    have ht := hp r (by omega)
    obtain ⟨hh, hle⟩ := ih (fun i hi => hp i (by omega))
    have h : (a+b) / P r = a / P r + b / P r + carryAt a b (P r) := fold_carry a b (P r) ht
    have h1 := carryAt_small a b (P r) ht
    simp only [total]
    omega

theorem detect_carries (P : Nat → Nat) (a b r : Nat) (hp : ∀ i, i < r → 0 < P i) :
    colour P r (a+b) % (r+1) = (colour P r a + colour P r b) % (r+1) ↔
    carries P r a b = 0 := by
  obtain ⟨hh, hle⟩ := colour_eq P a b r hp
  rw [hh]
  constructor
  · intro he
    let c := colour P r a + colour P r b
    let k := carries P r a b
    change (c+k) % (r+1) = c % (r+1) at he
    have h1 := Nat.mod_add_div c (r+1)
    have h2 := Nat.mod_add_div (c+k) (r+1)
    have h3 : c / (r+1) ≤ (c+k) / (r+1) := Nat.div_le_div_right (Nat.le_add_right c k)
    by_cases h0 : c / (r+1) = (c+k) / (r+1)
    · rw [h0] at h1
      change k = 0
      omega
    · have h4 := Nat.mul_le_mul_left (r+1)
        (show c / (r+1) + 1 ≤ (c+k) / (r+1) by omega)
      rw [Nat.mul_succ] at h4
      change k ≤ r at hle
      omega
  · intro he
    rw [he, Nat.add_zero]

/-- Both output levels used by the Koszul pivots are legal endpoints. -/
theorem nested_endpoint {n t j : Nat} (ht : 0 < t) (hj : Endpoint (n/t) j) :
    Endpoint n j := by
  obtain ⟨h, x, hx, hq⟩ := hj
  exact ⟨h,t*x,Nat.mul_pos ht hx, by rwa [← Nat.div_div_eq_div_mul]⟩

theorem pivot_level {n x : Nat} (hx : Endpoint n x) :
    (n/x)*x ≤ n ∧ n < (n/x+1)*x ∧ n < (n/x)*(x+1) := by
  have hn : 0 < n/x := by
    have h := dual_involution hx
    by_cases hh : n/x = 0
    · rw [hh, Nat.div_zero] at h
      exact False.elim ((Nat.ne_of_gt hx.1) h.symm)
    · exact Nat.pos_of_ne_zero hh
  refine ⟨Nat.div_mul_le_self n x, ?_, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hx.1).mp (by omega)
  · rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hn).mp (by rw [dual_involution hx]; omega)

theorem pivot_levels_distinct {n x : Nat} (hx : 0 < n/x) : n/x ≠ (n/2)/x := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
  omega

/-- W15. If e copies of a prime have already been stripped, and the first
    factor receives k copies in total, exactly one legal allocation remains. -/
theorem split_prime_power {e r k : Nat} (h : k ≤ e+r) :
    min e k ≤ e ∧ k - min e k ≤ r ∧ min e k + (k - min e k) = k ∧
    (min e k < e → k - min e k = 0) ∧
    ∀ a i : Nat, a ≤ e → i ≤ r → a+i = k → (a < e → i = 0) →
      a = min e k ∧ i = k - min e k := by
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  intro a i ha hi hk him
  omega

/-- The transferred input must keep the same right-hand cutoff. -/
theorem after_grouping {n q x : Nat} (hq : 0 < q) :
    x*q ≤ n ↔ x ≤ n/q := (Nat.le_div_iff_mul_le hq).symm

/-- No modular ambiguity inside the two windows. -/
theorem recover_word_tag (z : Int) (lo : -8 < z) (hi : z ≤ 6) :
    (1 ≤ z % 16 ∧ z % 16 ≤ 6) ↔ 0 < z := by omega

theorem recover_field_tag (z : Int) (lo : -4 < z) (hi : z ≤ 2) :
    (1 ≤ z % 8 ∧ z % 8 ≤ 2) ↔ 0 < z := by omega

theorem word_window_criterion {v n W : Nat} {z : Int}
    (safe : z ≤ 0 → v ≤ n)
    (miss : v ≤ n → 0 < z → n < v + W)
    (range : n < v + W → v ≤ n → -8 < z ∧ z ≤ 6) :
    v ≤ n ↔ z ≤ 0 ∨ (n < v + W ∧ v ≤ n ∧ 1 ≤ z % 16 ∧ z % 16 ≤ 6) := by
  constructor
  · intro hv
    by_cases h : z ≤ 0
    · exact Or.inl h
    · have t := miss hv (by omega)
      obtain ⟨hl,hr⟩ := range t hv
      exact Or.inr ⟨t,hv,(recover_word_tag z hl hr).mpr (by omega)⟩
  · rintro (h | h)
    · exact safe h
    · exact h.2.1

/-- One integer strictly separating two triples transmits a label gap. -/
theorem label_gap {a b c d t r : Int}
    (h : b + c + t ≤ r) (k : r < a + d + t) : b-a < d-c := by omega

/-- The Section 41 central interval pivot, once its elementary product margins
    have been checked. No analysis is used in this discrete verification. -/
theorem window_pivot {n x t W : Nat} (hx : 0 < x) (ht : 0 < t)
    (hw : x*t < W) (gap : (x+1)*(x*t) < n) :
    let y := n/(x*t)
    x*t*y ≤ n ∧ n < x*t*y+W ∧ n < (x+1)*t*y := by
  let y := n/(x*t)
  have hxt := Nat.mul_pos hx ht
  have hle : x*t*y ≤ n := by unfold y; exact Nat.mul_div_le n (x*t)
  have huv : n < (y+1)*(x*t) := (Nat.div_lt_iff_lt_mul hxt).mp (by omega)
  have hxy : x+1 ≤ y := (Nat.le_div_iff_mul_le hxt).mpr (by omega)
  have hlt := Nat.mul_le_mul_left t hxy
  rw [Nat.add_mul y 1, Nat.one_mul, Nat.mul_comm y] at huv
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm t x] at hlt
  change x*t*y ≤ n ∧ n < x*t*y+W ∧ n < (x+1)*t*y
  rw [Nat.add_mul x 1, Nat.one_mul, Nat.add_mul]
  omega

end BlockSieve

