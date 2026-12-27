import BSV2.RAMImage
import BSV2.AppendixEngine

/-! The fixed gate interpreter on the very same indexed shear tables
produced in Appendix A. Duration includes zero initialization and
scattering the selected outputs to their consecutive addresses. -/
namespace BSV2.RAM.Tape
open Appendix Appendix.Gen Tensor Planes
variable {b L k j B : ℕ} [NeZero b] {α : ℝ}

def cubeCode (k : ℕ) : BoolGrid k ≃ Fin (2^k) := wordCode (Equiv.refl (Fin 2)) k

def BatchOK (B L : ℕ) (P : ShearTable (ZMod b) k) :=
  ∀ (s : Mem) (x : BoolGrid k → V b L),
    ∃ w, Cmd.Runs (image (cubeCode k) (cubeCode k) P x)
      (callRegs s L 0 (4*P.count) (base P.count (2^k)) (2^k) (2^k) P.count) B
      (duration b P.count (2^k)) w (execute b) ∧
      Loaded (cubeCode k) w (endAt (base P.count (2^k)) (2^k) P.count)
        (fun o l => shearPower k (fun i => x i l) o)

theorem batch_ok (h : Space b L B) (P : ShearTable (ZMod b) k)
    (hb : capacity (2^k) (2^k) P.count ≤ B) (hp : P.Good (shearPower k)) :
    BatchOK B L P :=
  fun s x => from_image _ _ P x s h hb hp

omit [NeZero b] in
theorem duration_estimate (b k N C : ℕ) (ha : 0 ≤ α)
    (h : (N:ℝ) ≤ C * (2:ℝ)^k * ((k:ℝ)+1)^α) :
    (duration b N (2^k):ℝ) ≤ (49+(C:ℝ)*perGate b)*(2:ℝ)^k*((k:ℝ)+1)^α := by
  have hp : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hr := Real.one_le_rpow (by linarith : (1:ℝ) ≤ (k:ℝ)+1) ha
  have h₁ := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (perGate b))
  have h₂ := mul_le_mul_of_nonneg_left hr (show 0 ≤ (2:ℝ)^k by positivity)
  unfold duration
  push_cast
  linarith

theorem shear_replay (A : Engine (ZMod b)) {T : A.Source}
    (ht : Appendix.Gen.Valid A.phase j T) (hj : 1 ≤ j)
    (ha : theta j ≤ α) (h : Space b L B) (k : ℕ) :
    let P := A.table T ht.1 ht.2.1 k
    capacity (2^k) (2^k) P.count ≤ B →
      BatchOK B L P ∧ (duration b P.count (2^k):ℝ) ≤
        (49+(A.charge T:ℝ)*perGate b)*(2:ℝ)^k*((k:ℝ)+1)^α := by
  have hα := (theta_pos j).le.trans ha
  obtain ⟨hp,he⟩ := A.table_correct ht hj ha hα k
  intro P hB
  exact ⟨batch_ok h P hB hp,duration_estimate _ _ _ _ hα he⟩

end BSV2.RAM.Tape
