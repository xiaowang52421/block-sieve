import BSV2.AppendixEngineExists

/-!
A single integer majorant covers every component and every stage. Its
argument is the accepted code, not a real constant chosen from an
asymptotic estimate. A finite successful search recovers the same table.
-/
namespace BSV2.Appendix.Gen
open Tensor

def fee (z : ℕ) := 62208*(2*z+3^(3*z))

theorem fee_mono : Monotone fee := by
  intro i j h
  unfold fee
  gcongr

theorem code_lt_fee (z : ℕ) : z < fee z := by
  have h : 0 < 3^(3*z) := by positivity
  unfold fee
  omega

theorem theta_stage (j : ℕ) : theta j ≤ Cost.stageRate j := by
  unfold theta Cost.stageRate
  have hp : (0:ℝ) ≤ 1/(2*j) := by positivity
  linarith

namespace Engine
variable {R : Type} [CommRing R] (A : Engine R) {j v z : ℕ}

theorem coefficient_bound (T : A.Source) (hw : T.width ≤ z) (hr : T.rows ≤ z)
    (hs : T.code.size ≤ z) :
    coefficient A.radix T ≤ 2*(2*z+3^(3*z)) := by
  have hl := A.range.2
  have hd : reserve T.width T.rows ≤ 3*z := by unfold reserve;omega
  unfold coefficient fixedCost
  gcongr
  norm_num

theorem charge_bound (T : A.Source) (hw : T.width ≤ z) (hr : T.rows ≤ z)
    (hs : T.code.size ≤ z) : A.charge T ≤ fee z := by
  have hpos : 1 ≤ coefficient A.radix T := by
    have h := A.range.1
    unfold coefficient fixedCost
    have : 0 < A.radix^reserve T.width T.rows := by positivity
    omega
  have hq := (A.paired.charge_le _ hpos).trans
    (Nat.mul_le_mul A.leaves (A.coefficient_bound T hw hr hs))
  have hd : ScalarBlock.digits A.rank ≤ 72 :=
    Nat.mul_le_mul A.small (Nat.add_le_add A.small A.small)
  unfold charge shearCharge fee
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hq) hd).trans_eq (by ring)

theorem source_bound (j : ℕ) : A.charge (A.source j) ≤ fee (A.code j) :=
  A.charge_bound _ (A.dimensions j).1 (A.dimensions j).2.1 (A.dimensions j).2.2

def selected (j k : ℕ) : ShearTable R k :=
  A.table (A.source j) (A.valid j).1 (A.valid j).2.1 k

def bounded (j v k : ℕ) : Option (ShearTable R k) :=
  (A.lookup j v).bind fun T =>
    if h : 2 ≤ T.width ∧ 1 ≤ T.rows then some (A.table T h.1 h.2 k) else none

theorem bounded_eq (h : fee (A.code j) ≤ v) (k : ℕ) :
    A.bounded j v k = some (A.selected j k) := by
  rw [bounded,lookup_eq,ite_eq_left ((code_lt_fee _).trans_le h),Option.bind_some,
    dite_eq_left (show 2 ≤ (A.source j).width ∧ 1 ≤ (A.source j).rows from
      ⟨(A.valid j).1,(A.valid j).2.1⟩)]
  rfl

theorem selected_correct (hj : 3 ≤ j) (h : fee (A.code j) ≤ v) (k : ℕ) :
    (A.selected j k).Good (shearPower k) ∧
      ((A.selected j k).count:ℝ) ≤ v * (2:ℝ)^k * ((k:ℝ)+1)^Cost.stageRate j := by
  have ha := theta_stage j
  have hα := (theta_pos j).le.trans ha
  obtain ⟨hp,hc⟩ := A.table_correct (A.valid j) (by omega) ha hα k
  have hv := (A.source_bound j).trans h
  exact ⟨hp,hc.trans (by gcongr)⟩

theorem selected_count (hj : 3 ≤ j) (h : fee (A.code j) ≤ v) (k : ℕ) :
    (A.selected j k).count ≤ v*2^k*(k+1) := by
  have hh := (A.selected_correct hj h k).2
  have h1 := (Cost.stage_range hj).2
  have hm := Real.rpow_le_rpow_of_exponent_le (by simp : (1:ℝ) ≤ k+1) h1
  rw [Real.rpow_one] at hm
  exact_mod_cast hh.trans (mul_le_mul_of_nonneg_left hm (by positivity))

theorem kernels (hj : 3 ≤ j) (h : fee (A.code j) ≤ v) :
    Cost.Kernels R v 1 (Cost.stageRate j) := by
  refine ⟨fun k => (A.selected j k).count,fun k => (A.selected_correct hj h k).1.feasible,?_⟩
  rw [pow_one]
  exact fun k => (A.selected_correct hj h k).2

end Engine
end BSV2.Appendix.Gen
