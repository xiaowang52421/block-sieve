import BSV2.RAMShortRows

/-! Explicit time recurrence. The sum of the child lengths is exactly
twice the input length, including all zero-padding positions. -/
namespace BSV2.RAM.Short
open DFT
variable {J : Job} {D P B : ℕ}

def stepTime (J : Job) (D : ℕ) :=
  44+(62+((14+forwardTime J.j J.T)+((14+forwardTime J.j J.T)+
    (childrenTime J D+(20+inverseTime J.j J.T)))))

theorem stepTime_eq (h : Valid J (D+1) P B) :
    stepTime J D = 195+200*J.K+114*J.j+496*(J.j*J.K)+33*J.N + 2*duration D J.h J.K := by
  have ht : J.N*J.L=2*J.K := (J.doubled h.length).symm
  have hc : childrenTime J D = 3+33*J.N+2*duration D J.h J.K := by
    unfold childrenTime duration
    calc
      _ = 3+33*J.N+factor D*(J.h+2)*(J.N*J.L) := by ring
      _ = _ := by rw [ht]; ring
  rw [stepTime,hc]
  unfold forwardTime inverseTime fftTime Job.T
  ring

theorem stepTime_le (h : Valid J (D+1) P B) :
    1+(1+stepTime J D) ≤ duration (D+1) J.h J.K := by
  have hn := Nat.le_mul_of_pos_right J.N J.block
  rw [← J.doubled h.length,Job.T] at hn
  have hj : J.j ≤ J.h+2 := by unfold Job.j Job.q; omega
  have hjk := Nat.mul_le_mul_right J.K hj
  have hj' := Nat.le_mul_of_pos_right J.j h.positive
  have hk := Nat.le_mul_of_pos_left J.K (show 0 < J.h+2 by omega)
  have hp := h.positive
  have he : duration (D+1) J.h J.K = 2000*((J.h+2)*J.K)+2*duration D J.h J.K := by
    unfold duration; rw [factor]; ring
  rw [he,stepTime_eq h]
  omega

end BSV2.RAM.Short
