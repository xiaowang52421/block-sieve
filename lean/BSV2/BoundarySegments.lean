import BSV2.BoundaryMarking

/-!
Every prime starts a chain of successive powers and stops at the first
power exceeding n. A visited power generates exactly the two arithmetic
progressions intersecting the two input intervals.
-/
namespace BSV2.Boundary
open Finset
variable {n m W H ell p d x a k z lo hi : ℕ}

/-- Increasing progression of the positive multiples of d in (lo,hi]. -/
def segment (lo hi d : ℕ) : List ℕ :=
  (List.range' (lo/d+1) (hi/d - lo/d)).map fun t => t*d

theorem segment_length (lo hi d : ℕ) : (segment lo hi d).length = hi/d-lo/d := by
  rw [segment,List.length_map,List.length_range']

theorem segment_nodup (hd : 0 < d) (lo hi : ℕ) : (segment lo hi d).Nodup :=
  (List.nodup_range' ..).map fun _ _ h => Nat.eq_of_mul_eq_mul_right hd h

theorem mem_segment (hd : 0 < d) :
    z ∈ segment lo hi d ↔ lo < z ∧ z ≤ hi ∧ d ∣ z := by
  rw [segment,List.mem_map]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨i,hi',he⟩ := List.mem_range'.mp ht
    rw [one_mul] at he
    exact ⟨(Nat.div_lt_iff_lt_mul hd).mp (by omega),
      (Nat.le_div_iff_mul_le hd).mp (by omega),dvd_mul_left _ _⟩
  · rintro ⟨hl,hh,dvd⟩
    have ht : lo/d < z/d := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.div_mul_cancel dvd]; exact hl)
    have hu : z/d ≤ hi/d := Nat.div_le_div_right hh
    refine ⟨z/d,List.mem_range'.mpr ⟨z/d-(lo/d+1),by omega,?_⟩,Nat.div_mul_cancel dvd⟩
    rw [one_mul]
    omega

theorem segment_exact (hd : 0 < d) (lo hi : ℕ) :
    (segment lo hi d).toFinset = (Ioc lo hi).filter (d ∣ ·) := by
  ext x
  rw [List.mem_toFinset,mem_segment hd,mem_filter,mem_Ioc,and_assoc]

theorem visits_exact (n m W : ℕ) (hd : 0 < d) :
    (segment (n-W) n d).length + (segment 0 m d).length = rawVisitsAt n m W d := by
  rw [← List.toFinset_card_of_nodup (segment_nodup hd _ _),
      ← List.toFinset_card_of_nodup (segment_nodup hd _ _),
      segment_exact hd,segment_exact hd,rawVisitsAt]
  have h : Ioc 0 m = Icc 1 m := by ext x; rw [mem_Ioc,mem_Icc]; omega
  rw [h]

/-- Successive powers with a fuel bound. The carried x is the current power.
The exponent is emitted before the recursive multiplication. -/
def expScan (n p a x : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => if x ≤ n then a :: expScan n p (a+1) (x*p) k else []

def expTests (n p x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if x ≤ n then expTests n p (x*p) k + 1 else 1

theorem expTests_le (n p x k a : ℕ) : expTests n p x k ≤ (expScan n p a x k).length + 1 := by
  induction k generalizing a x with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    by_cases h : x ≤ n
    · rw [expTests,expScan,ite_eq_left h,ite_eq_left h,List.length_cons]
      exact Nat.succ_le_succ (ih _ _)
    · rw [expTests,expScan,ite_eq_right h,ite_eq_right h]
      exact le_rfl

theorem mem_expScan (hp : 0 < p) :
    z ∈ expScan n p a (p^a) k ↔ a ≤ z ∧ z < a+k ∧ p^z ≤ n := by
  induction k generalizing a with
  | zero => exact iff_of_false List.not_mem_nil (fun hz => hz.2.1.not_ge hz.1)
  | succ k ih =>
    rw [expScan]
    by_cases h : p^a ≤ n
    · rw [ite_eq_left h,List.mem_cons,← pow_succ,ih]
      constructor
      · rintro (rfl|⟨h1,h2,h3⟩)
        · exact ⟨le_rfl,by omega,h⟩
        · exact ⟨by omega,by omega,h3⟩
      · rintro ⟨h1,h2,h3⟩
        rcases Nat.eq_or_lt_of_le h1 with rfl|h1
        · exact Or.inl rfl
        · exact Or.inr ⟨h1,by omega,h3⟩
    · rw [ite_eq_right h]
      exact iff_of_false (List.not_mem_nil) (fun h' => h ((Nat.pow_le_pow_right hp h'.1).trans h'.2.2))

theorem expScan_nodup (hp : 0 < p) (n a k : ℕ) : (expScan n p a (p^a) k).Nodup := by
  induction k generalizing a with
  | zero => exact List.nodup_nil
  | succ k ih =>
    by_cases h : p^a ≤ n
    · rw [expScan,ite_eq_left h,← pow_succ,List.nodup_cons]
      exact ⟨fun hz => (Nat.not_succ_le_self a) ((mem_expScan hp).mp hz).1,ih _⟩
    · rw [expScan,ite_eq_right h]
      exact List.nodup_nil

def powersAt (n H p : ℕ) : List ℕ := expScan n p 1 p (2*H)

theorem powersAt_nodup (hp : 0 < p) (n H : ℕ) : (powersAt n H p).Nodup := by
  simpa only [powersAt,pow_one] using expScan_nodup hp n 1 (2*H)

theorem powersAt_exact (hp : 0 < p) (n H : ℕ) :
    (powersAt n H p).toFinset = (Icc 1 (2*H)).filter fun a => p^a ≤ n := by
  ext a
  have h := mem_expScan (n:=n) (z:=a) (a:=1) (k:=2*H) hp
  rw [pow_one] at h
  rw [List.mem_toFinset,powersAt,h,mem_filter,mem_Icc]
  omega

theorem powersAt_sum (n m H : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ p ∈ prePrimes m, ((powersAt n H p).map (f p)).sum) =
      ∑ pa ∈ powerPairs n m H, f pa.1 pa.2 := by
  rw [prePrimes_exact,powerPairs,sum_filter,sum_product]
  refine sum_congr rfl fun p hp => ?_
  have hpp := (Nat.mem_primesLE.mp hp).2.pos
  rw [← List.sum_toFinset _ (powersAt_nodup hpp n H),powersAt_exact hpp,sum_filter]

theorem powerTests_le (n m H : ℕ) :
    ∑ p ∈ prePrimes m, expTests n p p (2*H) ≤ (powerPairs n m H).card + m.primesLE.card := by
  calc
    _ ≤ ∑ p ∈ prePrimes m, ((powersAt n H p).length + 1) :=
      sum_le_sum fun p _ => expTests_le n p p _ 1
    _ = _ := by
      have ht := powersAt_sum n m H (fun _ _ => 1)
      simp only [List.map_const',List.sum_replicate,smul_eq_mul,mul_one,← card_eq_sum_ones] at ht
      rw [sum_add_distrib,ht,← card_eq_sum_ones,prePrimes_exact]

def segmentVisits (n m W H : ℕ) : ℕ :=
  ∑ p ∈ prePrimes m, ((powersAt n H p).map
    fun a => (segment (n-W) n (p^a)).length + (segment 0 m (p^a)).length).sum

theorem segmentVisits_eq (n m W H : ℕ) :
    segmentVisits n m W H = sieveVisits n m W H := by
  unfold segmentVisits sieveVisits
  rw [powersAt_sum n m H (fun p a =>
    (segment (n-W) n (p^a)).length + (segment 0 m (p^a)).length)]
  refine sum_congr rfl fun pa hpa => ?_
  have hp := (Nat.mem_primesLE.mp (mem_product.mp (mem_filter.mp hpa).1).1).2.pos
  exact visits_exact _ _ _ (Nat.pow_pos hp)

/-- Logical counts for the sieve loops and one final pass over the intervals. -/
def sieveLoops (n m W H : ℕ) : ℕ :=
  preSieveLoops m + (∑ p ∈ prePrimes m, expTests n p p (2*H)) +
    segmentVisits n m W H + (V n m W).card

theorem sieveLoops_le (n m W H : ℕ) : sieveLoops n m W H ≤ sieveWork n m W H := by
  rw [sieveLoops,sieveWork,segmentVisits_eq]
  have := preSieveLoops_le m
  have := powerTests_le n m H
  omega

theorem power_test_size (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hx : x ≤ n) (hp : p ≤ m) : x*p < 2^(3*H) := by
  have hn := product_height hm hH
  have hq := power_height hH
  rw [show 3*H=2*H+H by omega,pow_add]
  exact (Nat.mul_le_mul hx hp).trans_lt (Nat.mul_lt_mul_of_lt_of_lt hn hq)

end BSV2.Boundary
