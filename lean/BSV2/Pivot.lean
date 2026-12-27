import BSV2.PadPower

/-! Synthesize a single elementary shear from a zero entry with a unit
cofactor. Conjugating two diagonal gates isolates a column and then a row. -/
namespace BSV2.Kernel
open Matrix Finset
variable {R X : Type} [CommRing R] [Fintype X] [DecidableEq X] {α : ℝ}

def scale (i : X) (a : R) := diagonal fun j => if j=i then a else 1
def spike (i : X) (a : R) (M N : Matrix X X R) := M * scale i a * N

theorem scale_cost (hα : 0 ≤ α) (i : X) (a : R) : Efficient α (scale i a) :=
  Efficient.diag hα _

theorem scale_pair (i : X) {a b : R} (h : a*b=1) :
    scale i a * scale i b = 1 := by
  rw [scale,scale,diagonal_mul_diagonal]
  have he : (fun j => (if j=i then a else 1)*(if j=i then b else 1)) = fun _ => 1 := by
    funext j
    split <;> simp [h]
  rw [he]
  rfl

theorem Efficient.spike_cost {M N : Matrix X X R} (hM : Efficient α M)
    (hN : Efficient α N) (hα : 0 ≤ α) (i : X) (a : R) :
    Efficient α (spike i a M N) := (hM.mul (scale_cost hα i a)).mul hN

variable {M N : Matrix X X R}

theorem spike_pair (h : M*N=1) (i : X) {a b : R} (hab : a*b=1) :
    spike i a M N * spike i b M N = 1 := by
  have hr := mul_eq_one_comm.mp h
  unfold spike
  rw [mul_assoc,← mul_assoc N,← mul_assoc N, hr, one_mul,← mul_assoc,
    mul_assoc M (scale i a),scale_pair i hab,mul_one,h]

theorem spike_entry (h : M*N=1) (i : X) (a : R) (r s : X) :
    spike i a M N r s = (if r=s then 1 else 0) + (a-1)*M r i*N i s := by
  rw [spike,Matrix.mul_apply]
  have he (j : X) : (M * scale i a) r j * N j s =
      M r j*N j s + if j=i then (a-1)*M r i*N i s else 0 := by
    rw [scale, mul_diagonal]
    by_cases hj : j=i
    · subst j; simp;ring
    · simp [hj]
  simp only [he,sum_add_distrib,← Matrix.mul_apply,h,Matrix.one_apply,sum_ite_eq',mem_univ,
    ite_true]

def elementary (j i : X) (a : R) : Matrix X X R :=
  Matrix.of fun r s => (if r=s then 1 else 0) + if r=j ∧ s=i then a else 0

theorem isolated {j i : X} (hji : j ≠ i) {a b : R} (hab : a*b=1)
    (h : M*N=1) (hi : M i i=0) :
    let P := spike i a M N
    let Q := spike i b M N
    let U := spike i b P Q
    let V := spike i a P Q
    spike j a U V * scale j b = elementary j i ((a-1)^3*M j i*N i i) := by
  intro P Q U V
  have hp : P*Q=1 := spike_pair h i hab
  have hu : U*V=1 := spike_pair hp i (by rw [mul_comm,hab])
  have hq (s : X) : Q i s = if i=s then 1 else 0 := by
    change spike i b M N i s = _
    rw [spike_entry h,hi,mul_zero,zero_mul,add_zero]
  have hc (r : X) : U r j = if r=j then 1 else 0 := by
    change spike i b P Q r j = _
    rw [spike_entry hp,hq,ite_eq_right hji.symm,
      mul_zero,add_zero]
  have hr (s : X) : V j s = (if j=s then 1 else 0) +
      (a-1)*((a-1)*M j i*N i i)*(if i=s then 1 else 0) := by
    change spike i a P Q j s = _
    rw [spike_entry hp,hq,show P j i = (a-1)*M j i*N i i by
      change spike i a M N j i = _
      rw [spike_entry h,ite_eq_right hji,zero_add]]
  ext r s
  rw [scale,mul_diagonal,spike_entry hu,hc,hr,elementary,of_apply]
  by_cases h₁ : r=j
  · subst r
    by_cases h₂ : s=j
    · subst s; simp [hji,hji.symm];linear_combination hab
    · by_cases h₃ : s=i
      · subst s; simp [hji,hji.symm];ring
      · simp [h₂,Ne.symm h₂,h₃,Ne.symm h₃]
  · by_cases h₂ : s=j
    · subst s; simp [h₁]
    · simp [h₁,h₂]

end BSV2.Kernel
