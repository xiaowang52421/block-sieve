import BSV2.DyadicSteps

/-! Natural addressing, word-length bounds for the twiddles, and a
single butterfly formula for every destination cell. -/
namespace BSV2.Dyadic
open Finset
variable {X M A k i : ℕ}

def first (M A i : ℕ) := (i/A%M)*(2*A)+i%A
def twist (X M A i : ℕ) := (2*X/(2*M))*(i/A)

theorem quotient_bounds (ha : 0 < A) (hi : i < M*A) :
    i/A < M ∧ i%A < A := ⟨(Nat.div_lt_iff_lt_mul ha).mpr hi,Nat.mod_lt _ ha⟩

theorem first_lt (hm : 0 < M) (ha : 0 < A) (i : ℕ) :
    first M A i + A < 2*M*A := by
  have h := Nat.mul_le_mul_right (2*A) (Nat.mod_lt (i/A) hm)
  rw [Nat.succ_mul,show M*(2*A)=2*M*A by ring] at h
  have := Nat.mod_lt i ha
  unfold first
  omega

theorem twist_lt (hx : 0 < X) (ha : 0 < A) (hd : 2*M ∣ 2*X) (hi : i < 2*M*A) :
    twist X M A i < 2*X := by
  have h := Nat.div_pos (Nat.le_of_dvd (show 0 < 2*X by omega) hd)
    (show 0 < 2*M from Nat.pos_of_dvd_of_pos hd (by omega))
  exact (Nat.mul_lt_mul_of_pos_left (quotient_bounds ha hi).1 h).trans_eq (Nat.div_mul_cancel hd)

theorem layer_step (x : ℕ → Ring X) (hm : 0 < M) (ha : 0 < A) (hd : 2*M ∣ 2*X)
    (i : ℕ) : layer X (2*M) A x i =
      layer X M (2*A) x (first M A i) +
        (2:Ring X)^twist X M A i * layer X M (2*A) x (first M A i+A) := by
  have hr := Nat.mod_lt i ha
  have hr' : i%A < 2*A := by omega
  have hr'' : A+i%A < 2*A := by omega
  have hd' := (dvd_mul_left M 2).trans hd
  rw [layer,butterfly x hm hd,first,Nat.add_assoc, Nat.add_comm (i%A) A,
    layer_at x hr',layer_at x hr'',strand_mod x hd',strand_mod x hd',root,← pow_mul]
  rfl

end BSV2.Dyadic
