import BSV2.AppendixCubeRowsRun

/-!
The numerical majorant used by SparseCount can refer to this exact
charged dispatch loop. At every k it also covers the corresponding
net. The radius of *installed* tables remains a separate premise of
each RAM execution theorem.
-/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM RAM.Tape RAM.Planes Tensor
variable {b k L B a d t n S i j N : ℕ} {m s w : Mem}
  {x : BoolGrid k → V b L}
variable {P : Plan b} {M r : ℕ}
variable {F : Fin M → Job b}
open Cost SparseCount
attribute [local instance] part_ne
variable {A₀ : Machines b} {D : Suite A₀}
  {G C K : ℕ} {α : ℝ}

def Plan.unitTime (P : Plan b) (k : ℕ) := P.sendTime k + 52

theorem Plan.dispatchTime (P : Plan b) (F : Fin M → Job b) :
    P.batchTime 49 F = 3+∑ i, P.unitTime (F i).k := by
  unfold batchTime unitTime
  congr 1
  exact Finset.sum_congr rfl fun i _ => by omega

structure Paid (P : Plan b) (C : ℕ) (α : ℝ) : Prop where
  proof : ∀ k, Feasible (R:=ZMod b) (shearPower k) (P.unitTime k)
  bound : ∀ k, (P.unitTime k:ℝ) ≤ C*(2:ℝ)^k*((k:ℝ)+1)^α

theorem Paid.mono {C' : ℕ} (h : Paid P C α) (hc : C ≤ C') : Paid P C' α := by
  refine ⟨h.proof,fun k => (h.bound k).trans ?_⟩
  gcongr

theorem Paid.law (h : Paid P C α) (G : ℕ) : KernelLaw G C α P.unitTime :=
  fun k _ => h.bound k

theorem Paid.kernels {v p : ℕ} (h : Paid P C α) (hc : C ≤ v^p) :
    Kernels (ZMod b) v p α := ⟨_,h.proof,(h.mono hc).bound⟩

def classicConstant (b : ℕ) := opCost b 4 8+275

def fastConstant (b v : ℕ) := 531+v*perGate b

theorem standard_paid (b t K : ℕ) : Paid (standard b t K) (classicConstant b) 1 := by
  refine ⟨fun k => (shear_classical k).mono ?_,fun k => ?_⟩
  · have h : 2^k ≤ Cube.passCost b k+3 := by
      unfold Cube.passCost
      have h := Nat.le_mul_of_pos_right (2^k) (by omega : 0 < opCost b 4 8+13)
      omega
    have he := Nat.mul_le_mul_left k h
    simp only [Plan.unitTime,Plan.sendTime,standard,Cube.time]
    have : 1 ≤ 2^k := Nat.one_le_two_pow
    omega
  · have hp : 1 ≤ 2^k := Nat.one_le_two_pow
    have hu : (standard b t K).unitTime k ≤ classicConstant b * 2^k*(k+1) := by
      unfold Plan.unitTime classicConstant
      nlinarith only [hp,standard_cost b t K k,Nat.zero_le (k*2^k)]
    rw [Real.rpow_one]
    exact_mod_cast hu

theorem Cache.paid (h : Cache D n S t m) (q : Part b) :
    Paid (optimized D q n S t) (fastConstant (Part.modulus q) (ell n))
      (stageRate (stage D.registry.spent n)) := by
  have hp := h.pages q
  refine ⟨fun k => ⟨_,(Book.good hp k).run,?_⟩,fun k => ?_⟩
  · rw [DAG.size_toNet]
    let N := (table D q n k).count
    have hu := Nat.le_mul_of_pos_right N (by unfold perGate;omega : 0 < perGate (Part.modulus q))
    change N ≤ _
    have : 1 ≤ 2^k := Nat.one_le_two_pow
    change N ≤ 58+(178+(35+N*perGate (Part.modulus q)+2^k*14))+156+2^k*38+52
    omega
  · have ha := (stage_range (Book.stage hp)).1
    have h₁ : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    have h₂ := Real.one_le_rpow (by linarith : (1:ℝ) ≤ (k:ℝ)+1)
      (by linarith : 0 ≤ stageRate (stage D.registry.spent n))
    have hz := one_le_mul_of_one_le_of_one_le h₁ h₂
    have hc := h.send_cost q k
    unfold Plan.unitTime fastConstant
    push_cast
    linarith

end BSV2.Appendix.Gen.Emit.Bank
