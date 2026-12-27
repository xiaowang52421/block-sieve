import BSV2.RAMBurst

/-! A finite bound on the number of batches is needed. The actual
number of body executions is not supplied to the machine. -/
namespace BSV2.RAM
open Expr Finset
variable {m w s : Mem} {B t k i a d r : ℕ} {c : Cmd} {e : Expr}

theorem trials_le (k d : ℕ) :
    (∑ j ∈ range d, trials k j) < 2^d ∧ (∑ j ∈ range d, trials k j) ≤ 2*k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,pow_succ]
    unfold trials at *
    split <;> omega

def burstTime (r d k t : ℕ) := r+2+d*11+2*k*(t+7)

theorem Chain.run (h : Chain a s B t c k m w) (ha : s i = a)
    (hb : a ≤ B) (hz : w a = 0) (hk : k ≤ B)
    (hc : Runs m s B r d e) (hd : k < 2^d) :
    Cmd.Runs m s B (burstTime r d k t) w (burst i e c) := by
  let P (j : ℕ) (v : Mem) := Chain a s B t c (k-(2^j-1)) v w
  have step (j : ℕ) (_ : j<d) (v : Mem) (hv : P j v) :
      ∃ u, Cmd.Runs v (push s j) B (batchTime k t j) u (batch i c) ∧ P (j+1) u :=
    Chain.batch_ok hv ha hb hz hk
  obtain ⟨v,hv,ht⟩ := Cmd.repeat_inv hc P (batchTime k t) h step
  unfold P at ht
  rw [Nat.sub_eq_zero_of_le (by omega : k ≤ 2^d-1)] at ht
  obtain rfl := ht.empty
  apply hv.mono
  have he : ∀ j, batchTime k t j + 3 = 11+trials k j*(t+7) :=
    fun j => by unfold batchTime; omega
  simp only [he,sum_add_distrib,sum_const,card_range,smul_eq_mul,← sum_mul,burstTime]
  have hh := Nat.mul_le_mul_right (t+7) (trials_le k d).2
  omega

end BSV2.RAM
