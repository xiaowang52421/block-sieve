import BSV2.AppendixSuite

/-! The supremum in the previous stage definition equals an ordinary
scan, stopped at the first incomplete stage. No unbounded stage test is
performed by the running algorithm. -/
namespace BSV2.Appendix.Gen
open Finset Cost
variable {b j v : ℕ} {A : Machines b}

namespace Registry
variable (D : Registry A)

theorem missed (v : ℕ) : ∃ j, ¬ D.single j ≤ v :=
  ⟨v,fun h => (Nat.lt_irrefl v) (max_le_iff.mp h).1⟩

def miss (v : ℕ) := Nat.find (D.missed v)

theorem miss_le (v : ℕ) : D.miss v ≤ v :=
  Nat.find_min' (D.missed v) (fun h => (Nat.lt_irrefl v) (max_le_iff.mp h).1)

theorem single_iff (hj : j ≤ D.miss v) :
    D.single j ≤ v ↔ j < D.miss v := by
  refine ⟨fun h => hj.lt_of_ne ?_,fun h => not_not.mp (Nat.find_min (D.missed v) h)⟩
  rintro rfl
  exact Nat.find_spec (D.missed v) h

theorem spent_iff : D.spent j ≤ v ↔ j < D.miss v := by
  constructor
  · intro h
    by_contra! h'
    exact Nat.find_spec (D.missed v) ((D.single_le _).trans ((D.spent_mono h').trans h))
  · intro h
    refine Finset.sup_le fun i hi => ?_
    have hi' := (Nat.le_of_lt_succ (mem_range.mp hi)).trans_lt h
    exact (D.single_iff hi'.le).mpr hi'

def output (v : ℕ) := if 3 < D.miss v then D.miss v-1 else 0

theorem stage_eq (n : ℕ) : stage D.spent n = D.output (ell n) := by
  let v := ell n
  let z := D.miss v
  have hz : z ≤ v := D.miss_le v
  have hm (i : ℕ) : i ∈ registered D.spent n ↔ 3 ≤ i ∧ i < z := by
    rw [registered,mem_filter,mem_range,D.spent_iff]
    exact ⟨And.right,fun h => ⟨(h.2.trans_le hz).trans (Nat.lt_succ_self _),h⟩⟩
  unfold stage output
  by_cases h : 3 < z
  · rw [ite_eq_left h]
    exact le_antisymm
      (Finset.sup_le fun i hi => by have := (hm i).mp hi;change i ≤ z-1;omega)
      (le_sup (f:=id) ((hm (z-1)).mpr (by omega)))
  · rw [ite_eq_right h]
    exact le_antisymm
      (Finset.sup_le fun i hi => by have := (hm i).mp hi;omega)
      (Nat.zero_le _)

end Registry

theorem Suite.single_iff (D : Suite A) :
    D.registry.single j ≤ v ↔ j<v ∧ b^6 ≤ v ∧ D.eligible j v D.parts := by
  simp only [Registry.single,max_le_iff,Finset.sup_le_iff,D.eligible_iff,
    mem_univ,true_implies,D.complete]
  rfl

end BSV2.Appendix.Gen
