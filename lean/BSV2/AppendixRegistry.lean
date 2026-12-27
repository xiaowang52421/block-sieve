import BSV2.AppendixUniformCharge

/-!
The requested stage is available only after all smaller stages have been
validated on every prime-power component. The parameter audit supplies
an optional additional lower bound, for instance the peak of the
arithmetic verification trace. The cap and the kernel coefficient refer
to the same accepted script.
-/
namespace BSV2.Appendix.Gen
open Tensor Cost Finset Filter
variable {b j v : ℕ}

structure Registry (A : Machines b) where
  audit : Part b → ℕ → ℕ

namespace Registry
variable {A : Machines b} (D : Registry A)

def need (q : Part b) (j : ℕ) := max (fee ((A q).code j)) (D.audit q j)

def single (j : ℕ) := max (j+1) (max (b^6) (univ.sup (fun q => D.need q j)))

def spent (j : ℕ) := (range (j+1)).sup D.single

theorem spent_mono : Monotone D.spent := fun _ _ h =>
  Finset.sup_le fun _ hi => le_sup (f:=D.single) (range_mono (Nat.succ_le_succ h) hi)

theorem single_le (j : ℕ) : D.single j ≤ D.spent j :=
  le_sup (f:=D.single) (mem_range.mpr (Nat.lt_succ_self _))

theorem need_le (q : Part b) (j : ℕ) : D.need q j ≤ D.spent j :=
  (le_sup (f:=fun q => D.need q j) (mem_univ q)).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (D.single_le j)))

theorem fee_le (q : Part b) (j : ℕ) : fee ((A q).code j) ≤ D.spent j :=
  (le_max_left _ _).trans (D.need_le q j)

theorem size_le (q : Part b) (j : ℕ) : (A q).size ≤ D.spent j :=
  (engine_size A q).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans (D.single_le j)))

theorem spent_le_iff :
    D.spent j ≤ v ↔ j < v ∧ b^6 ≤ v ∧ ∀ i ≤ j, ∀ q, D.need q i ≤ v := by
  constructor
  · intro hv
    have h := max_le_iff.mp ((D.single_le j).trans hv)
    exact ⟨h.1,(max_le_iff.mp h.2).1,
      fun i hi q => (D.need_le q i).trans ((D.spent_mono hi).trans hv)⟩
  · rintro ⟨hj,hb,h⟩
    refine Finset.sup_le (fun i hi => ?_)
    have hi' : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
    exact max_le (by omega) (max_le hb (Finset.sup_le (fun q _ => h i hi' q)))

theorem stages : StageBounds b D.spent :=
  fun j hj _ hv q => (A q).kernels hj ((D.fee_le q j).trans hv)

theorem inputs : Inputs b 1 (fun _ => 1) (den D.spent) := stage_inputs D.stages

include D in
theorem at_stage (hj : 3 ≤ j) : Inputs b 1 (fun _ => 1) (fun _ => 2*j) :=
  constant_inputs D.stages hj

theorem finite_search (hj : 3 ≤ j) (hv : D.spent j ≤ v) (q : Part b) (k : ℕ) :
    let P := (A q).selected j k
    (A q).bounded j v k = some P ∧ P.Good (shearPower k) ∧
      (P.count:ℝ) ≤ v * (2:ℝ)^k * ((k:ℝ)+1)^stageRate j ∧
      P.count ≤ v * 2^k * (k+1) := by
  have h := (D.fee_le q j).trans hv
  have hr := (A q).selected_correct hj h k
  exact ⟨(A q).bounded_eq h k,hr.1,hr.2,(A q).selected_count hj h k⟩

theorem eventually_search :
    ∀ᶠ n in atTop, ∀ q : Part b, ∀ k : ℕ,
      let j := stage D.spent n
      let P := (A q).selected j k
      (A q).bounded j (ell n) k = some P ∧ P.Good (shearPower k) ∧
        (P.count:ℝ) ≤ ell n * (2:ℝ)^k * ((k:ℝ)+1)^stageRate j ∧
        P.count ≤ ell n * 2^k * (k+1) := by
  filter_upwards [completed D.spent] with n hn
  exact D.finite_search hn.1 hn.2.2

end Registry
end BSV2.Appendix.Gen
