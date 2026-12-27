import BSV2.RAMLookupTables

/-! Polynomial intermediate ranges for the integer grid. -/
namespace BSV2.RAM.Lookup
open Grid
variable {n S N B x : ℕ}

def size (S : ℕ) := 256*S
def scale (S : ℕ) := 16*S
def unit (n S : ℕ) := n+size S+256
def allowance (n S : ℕ) := (unit n S)^5

theorem cum_at (hr : x ≤ N) : cumul N x ≤ N^3 := by
  rw [show (3:ℕ) = 2+1 by decide,pow_succ]
  exact (cumul_le _ _).trans (Nat.mul_le_mul_left _ hr)

theorem final_cum (N : ℕ) : cumul N N = cumulative N (2*N) := by
  rw [cumul,two_mul]

theorem cum_positive (hs : 0 < S) : 0 < cumul (size S) (size S) := by
  have h : 4 ≤ size S := by unfold size; omega
  have hp : 0 < (cumulative (size S) (2*size S):ℝ) :=
    lt_of_lt_of_le (by positivity) (denominator h)
  rw [final_cum]
  exact_mod_cast hp

theorem unit_min (n S : ℕ) : 256 ≤ unit n S := Nat.le_add_left _ _
theorem size_le (n S : ℕ) : size S ≤ unit n S := by unfold unit; omega
theorem scale_le (n S : ℕ) : scale S ≤ unit n S := by unfold unit scale size; omega
theorem input_le (n S : ℕ) : n ≤ unit n S := by unfold unit; omega

theorem unit_power (n S : ℕ) : unit n S ≤ (unit n S)^4 :=
  Nat.le_self_pow (by decide) _

theorem space_four (n S : ℕ) : 8*(unit n S)^4 ≤ allowance n S := by
  have h : 8 ≤ unit n S := (show 8 ≤ 256 by decide).trans (unit_min n S)
  rw [allowance,show (5:ℕ)=4+1 by decide,pow_succ' (unit n S) 4]
  exact Nat.mul_le_mul_right ((unit n S)^4) h

theorem unit_sq (n S : ℕ) : (unit n S)^2 ≤ (unit n S)^4 :=
  Nat.pow_le_pow_right ((show 0 < 256 by decide).trans_le (unit_min ..)) (by decide)

theorem space_basic (h : allowance n S ≤ B) :
    256 ≤ B ∧ size S ≤ B ∧ scale S ≤ B ∧ n+1 ≤ B ∧
      (size S)^3+2*size S ≤ B ∧ (unit n S)^4 ≤ B := by
  have h1 := (space_four n S).trans h
  have h2 := unit_power n S
  have h3 := unit_min n S
  have h4 := size_le n S
  have h5 := scale_le n S
  have h6 := input_le n S
  have h7 : size S ^3 ≤ (unit n S)^4 :=
    (Nat.pow_le_pow_left h4 3).trans (Nat.pow_le_pow_right (by omega) (by decide))
  omega

theorem cap_cum (n S : ℕ) (hx : x ≤ size S) : cumul (size S) x ≤ (unit n S)^3 :=
  (cum_at hx).trans (Nat.pow_le_pow_left (size_le n S) _)

theorem whole_part (n S : ℕ) (hx : x ≤ n) :
    scale S*Nat.log 2 x ≤ (unit n S)^4 :=
  (Nat.mul_le_mul (scale_le n S) ((log_le x).trans (hx.trans (input_le n S)))).trans
    (by rw [← sq]; exact unit_sq n S)

theorem fraction (n S : ℕ) (hx : x ≤ size S) :
    scale S*cumul (size S) x ≤ (unit n S)^4 := by
  rw [show (4:ℕ)=3+1 by decide,pow_succ']
  exact Nat.mul_le_mul (scale_le n S) (cap_cum n S hx)

theorem raw_le (hs : 0 < S) (hx : 0 < x) (hu : x ≤ n) :
    raw S x ≤ 2*(unit n S)^4 := by
  have hl := slot_range (show 0 < size S by unfold size; positivity) hx
  have hr : slot (size S) x-size S ≤ size S := by omega
  have he : cumul (size S) (slot (size S) x-size S) = cumulative (size S) (slot (size S) x) := by
    rw [cumul,Nat.add_sub_of_le hl.1]
  have h := fraction n S hr
  rw [he] at h
  rw [two_mul]
  exact Nat.add_le_add (whole_part n S hu) ((Nat.div_le_self _ _).trans h)

theorem threshold_le (n S : ℕ) : 16*cutoff n S ≤ 2*(unit n S)^4 := by
  have hm : H n ≤ unit n S := by
    have := (log_le n.sqrt).trans (Nat.sqrt_le_self n)
    unfold H unit
    omega
  rw [show 16*cutoff n S = 2*(H n*scale S) by unfold cutoff scale; ring]
  refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul hm (scale_le n S)).trans ?_)
  rw [← sq]
  exact unit_sq n S

theorem allowance_fits (hu : S ≤ n.sqrt) : allowance n S ≤ (n+2)^50 := by
  have h := hu.trans (Nat.sqrt_le_self n)
  have h1 : unit n S ≤ (n+2)^10 := by
    have h2 := Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 9
    rw [show (10:ℕ) = 9+1 by decide,pow_succ]
    exact (show unit n S ≤ 2^9*(n+2) by unfold unit size; omega).trans
      (Nat.mul_le_mul_right _ h2)
  rw [allowance,show (50:ℕ)=10*5 by decide,pow_mul]
  exact Nat.pow_le_pow_left h1 _

end BSV2.RAM.Lookup
