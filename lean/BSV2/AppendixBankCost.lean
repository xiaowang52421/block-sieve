import BSV2.AppendixBankPrepare

/-!
Uniform polynomial bounds in the height for a whole bank, including
the independent certificate lookup. They apply to any positive volume
cap N, without assumptions on the number or pattern of later calls.
-/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n N : ℕ} {A : Machines b}
  {s m w : Mem} {q : Part b}
attribute [local instance] part_ne
variable (D : Suite A) (C : Component A q)
variable {U e : ℕ}

theorem width_base (hv : v ≤ U) (hk : K+1 ≤ U) (hu : 100 ≤ U) :
    v+K+2 ≤ U^2 := by nlinarith

theorem height_steps (d : ℕ) (hv : v ≤ U) (hk : K+1 ≤ U)
    (hu : 100 ≤ U) (hn : 2^K ≤ N) :
    steps v K d ≤ N*U^(2*d) := by
  rw [steps,pow_mul]
  exact Nat.mul_le_mul hn (Nat.pow_le_pow_left (width_base hv hk hu) _)

theorem height_size (hv : v ≤ U) (hk : K+1 ≤ U) (hu : 100 ≤ U) (hn : 2^K ≤ N) :
    size v K ≤ N*U^15 := by
  have h : space v K ≤ N*U^(2*7) := (space_le ..).trans (height_steps _ hv hk hu hn)
  exact (Nat.mul_le_mul hk h).trans_eq (by rw [mul_left_comm,← pow_succ'])

def degree (d e : ℕ) := max (max e 15) (2*d+1)

theorem height_time (hv : v ≤ U) (hk : K+1 ≤ U) (hu : 100 ≤ U) (hn : 2^K ≤ N)
    (hc : D.certificateTime q v ≤ U^e) :
    time D C v K ≤ N*U^(degree C.degree e+1) := by
  let E := degree C.degree e
  have h₁ : 1 ≤ E := by unfold E degree;omega
  have h₂ : e ≤ E := by unfold E degree;omega
  have h₃ : 2*C.degree+1 ≤ E := by unfold E degree;omega
  have hN : 1 ≤ N := (Nat.one_le_two_pow).trans hn
  have h0 : 0<U := by omega
  have hT : U ≤ N*U^E := (Nat.le_self_pow (by omega : E ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ hN)
  have hC : D.certificateTime q v ≤ N*U^E := (hc.trans
    (Nat.pow_le_pow_right h0 h₂)).trans (Nat.le_mul_of_pos_left _ hN)
  have hS : (K+1)*steps v K C.degree ≤ N*U^E := by
    refine (Nat.mul_le_mul hk (height_steps _ hv hk hu hn)).trans ?_
    rw [mul_left_comm,← pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h0 h₃)
  have hR : 100*(N*U^E) ≤ N*U^(degree C.degree e+1) :=
    (Nat.mul_le_mul_right _ hu).trans_eq (by rw [mul_left_comm,← pow_succ'])
  refine le_trans ?_ hR
  unfold time duration
  rw [mul_add (K+1)]
  omega

end BSV2.Appendix.Gen.Emit.Bank
