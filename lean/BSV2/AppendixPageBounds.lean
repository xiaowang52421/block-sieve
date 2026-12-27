import BSV2.AppendixJob

/-! The same page size accommodates every earlier Fourier table and
the final shear table, for every width including zero. -/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {R : Type} [CommRing R] {A : Engine R}

namespace Job
variable (J : Job A)

theorem coefficient_le : coefficient A.radix J.template ≤ J.v := by
  have h := J.paid
  unfold fee at h
  obtain ⟨hd,hw,hn⟩ := A.dimensions J.j
  exact (A.coefficient_bound J.template hd hw hn).trans (by omega)

theorem table_count (i : ℕ) : (J.table i).count ≤ J.v*A.radix^i*(i+1) := by
  have he := (theta_stage J.j).trans (Cost.stage_range J.stage).2
  have hj : 1 ≤ J.j := (by decide : 1 ≤ 3).trans J.stage
  have h := (generated A.range.1 hj J.valid he i).2
  rw [Real.rpow_one] at h
  have hb : (J.table i).count ≤ coefficient A.radix J.template*A.radix^i*(i+1) := by
    change (tensorTable A.phase J.template J.valid.1 J.valid.2.1 i).count ≤ _
    exact_mod_cast h
  exact hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ J.coefficient_le))

theorem table_fit (i : ℕ) (hi : i < widths J.k) :
    4*(J.table i).count+A.radix^i ≤ J.size := by
  have ht : i ≤ J.k := by unfold widths at hi;omega
  have hv := J.volume i hi
  exact Nat.add_le_add (Nat.mul_le_mul_left 4 ((J.table_count i).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left J.v hv) (Nat.add_le_add_right ht 1)))) hv

theorem final_fit : 4*(A.selected J.j J.k).count+J.scale ≤ J.size := by
  have hv := Nat.le_mul_of_pos_left J.scale (by decide : 0 < 2)
  exact Nat.add_le_add (Nat.mul_le_mul_left 4
    ((A.selected_count J.stage J.paid J.k).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J.v hv)))) hv

theorem two : 2 ≤ J.control := Nat.le_add_left _ _

theorem small : J.control ≤ J.words :=
  (Nat.le_mul_of_pos_left J.control (show 0<J.t+2 by omega)).trans
    (Nat.le_mul_of_pos_right _ J.scale_pos)

theorem size_le : J.scale ≤ J.words :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (show 0<J.t+2 by omega)
    ((by decide : 0<2).trans_le J.two))

theorem start_le : J.t ≤ J.words :=
  ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _
    ((by decide : 0<2).trans_le J.two))).trans (Nat.le_mul_of_pos_right _ J.scale_pos)

end Job

theorem span_le (v k : ℕ) :
    span v k+1 ≤ 2^k*(v+k+2)^6 := by
  have h : 1 ≤ 2^k := Nat.one_le_two_pow
  unfold span
  have he : 4*(v*(2*2^k)*(k+1))+2*2^k+1 ≤ 2^k*(8*v*(k+1)+3) := by
    linarith
  refine he.trans (Nat.mul_le_mul_left _ ?_)
  have hv : 8*v*(k+1) ≤ 8*(v+k+2)^2 := by
    rw [pow_two,← mul_assoc]
    gcongr <;> omega
  have h1 : 8*(v+k+2)^2+3 ≤ (v+k+2)^6 := by
    have hc : 16 ≤ (v+k+2)^4 := Nat.pow_le_pow_left (show 2≤v+k+2 by omega) 4
    have hs : 1 ≤ (v+k+2)^2 := Nat.one_le_pow _ _ (by omega)
    rw [show 6=2+4 by rfl,pow_add]
    nlinarith
  omega

theorem space_le (v k : ℕ) : space v k ≤ 2^k*(v+k+2)^7 := by
  unfold space
  have h : widths k + 1 ≤ v+k+2 := by unfold widths;omega
  rw [mul_comm,pow_succ,← mul_assoc]
  exact Nat.mul_le_mul (span_le v k) h

end BSV2.Appendix.Gen.Emit
