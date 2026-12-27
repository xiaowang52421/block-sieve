import BSV2.DyadicPhase

/-! Autosorting radix-two passes: a state consists of a transform of
length M with A interleaved sequences. A stage doubles M and halves A.
All indices below are ordinary natural-number word indices. -/
namespace BSV2.Dyadic
open Finset
variable {X M A : ℕ}

theorem sum_blocks {R : Type*} [AddCommMonoid R] (A B : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (A*B), f i = ∑ j ∈ range A, ∑ r ∈ range B, f (j*B+r) := by
  induction A with
  | zero => simp
  | succ A ih => rw [Nat.succ_mul,sum_range_add,sum_range_succ,ih]

theorem even_odd {R : Type*} [AddCommMonoid R] (M : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (2*M), f i =
      (∑ j ∈ range M, f (2*j)) + ∑ j ∈ range M, f (2*j+1) := by
  rw [Nat.mul_comm 2,sum_blocks,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [Nat.mul_comm j]; simp [sum_range_succ]

theorem root_sq (hd : 2*M ∣ 2*X) (hm : 0 < M) : root X (2*M) ^ 2 = root X M := by
  have h : 2*X/(2*M)*2 = 2*X/M := by
    apply Nat.eq_of_mul_eq_mul_right hm
    rw [Nat.mul_assoc,Nat.div_mul_cancel hd,Nat.div_mul_cancel (dvd_mul_left M 2 |>.trans hd)]
  rw [root,root,← pow_mul,h]

def strand (X M A : ℕ) (x : ℕ → Ring X) (r k : ℕ) :=
  ∑ q ∈ range M, root X M ^ (k*q) * x (q*A+r)
def layer (X M A : ℕ) (x : ℕ → Ring X) (i : ℕ) := strand X M A x (i%A) (i/A)

theorem layer_zero (x : ℕ → Ring X) {i : ℕ} (hi : i < A) :
    layer X 1 A x i = x i := by
  simp [layer,strand,Nat.mod_eq_of_lt hi]

theorem layer_at (x : ℕ → Ring X) {r k : ℕ} (hr : r < A) :
    layer X M A x (k*A+r) = strand X M A x r k := by
  have hd : (k*A+r)/A = k := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega : 0 < A),Nat.div_eq_of_lt hr,Nat.zero_add]
  rw [layer,hd,Nat.mul_comm k A,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]

theorem strand_mod (x : ℕ → Ring X) (hd : M ∣ 2*X) (r k : ℕ) :
    strand X M A x r (k%M) = strand X M A x r k := by
  refine sum_congr rfl fun q _ => ?_
  have h : root X M^(k%M) = root X M^k := by
    conv => rhs; rw [← Nat.mod_add_div k M,pow_add,pow_mul,root_period hd,one_pow,mul_one]
  rw [pow_mul,pow_mul,h]

theorem butterfly (x : ℕ → Ring X) (hm : 0 < M) (hd : 2*M ∣ 2*X) (r k : ℕ) :
    strand X (2*M) A x r k =
      strand X M (2*A) x r k + root X (2*M)^k * strand X M (2*A) x (A+r) k := by
  unfold strand
  rw [even_odd,mul_sum]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun i _ => ?_
    rw [show k*(2*i) = 2*(k*i) by ring,pow_mul,root_sq hd hm,
      show 2*i*A+r = i*(2*A)+r by ring]
  · refine sum_congr rfl fun i _ => ?_
    rw [show k*(2*i+1) = k+2*(k*i) by ring,pow_add,pow_mul,root_sq hd hm,
      show (2*i+1)*A+r = i*(2*A)+(A+r) by ring,mul_assoc]

end BSV2.Dyadic
