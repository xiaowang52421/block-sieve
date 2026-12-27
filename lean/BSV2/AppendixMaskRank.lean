import BSV2.AppendixMaskStarts

/-! Counting ones and locating active positions in a short mask.
Ranks can be queried by a loop over the mask length. -/
namespace BSV2.Appendix.Gen.Emit
open Finset
variable {n : ℕ}

def rank (a : Mask n) := below (fun i => (a i).val)

theorem rank_zero (a : Mask n) : rank a 0 = 0 := by simp [rank,below]

theorem rank_all (a : Mask n) : rank a n = pop a := by
  unfold rank below pop
  apply sum_congr rfl
  exact fun i _ => ite_eq_left i.isLt

theorem rank_next (a : Mask n) (i : Fin n) :
    rank a (i.val+1) = rank a i.val + (a i).val := below_succ _ _

theorem rank_le (a : Mask n) (k : ℕ) : rank a k ≤ k := by
  by_cases h : k<n
  · change below _ (⟨k,h⟩ : Fin n).val ≤ k
    rw [← start_eq,DAG.start]
    refine (sum_le_sum (g:=fun _ => 1) (fun _ _ => ?_)).trans ?_
    · exact Nat.le_of_lt_succ (Fin.isLt _)
    · simp
  · have ht : rank a k = pop a := by
      unfold rank below pop
      apply sum_congr rfl
      exact fun i _ => ite_eq_left (by omega)
    exact ht.le.trans ((pop_le _).trans (by omega))

theorem rank_bound (a : Mask n) (k : ℕ) : rank a k ≤ n := by
  refine (show rank a k ≤ pop a from ?_).trans (pop_le _)
  unfold rank below pop
  exact sum_le_sum (fun _ _ => by split <;> first | exact le_rfl | exact Nat.zero_le _)

variable {X : Type} {Γ : Frame X} {t i : X → ℕ} {a : ∀ x, Mask (t x)}

namespace Coded

theorem rank (ha : Coded Γ (fun x => binary (t x)) a) (ht : Brief Γ t)
    (hi : Quick Γ i) :
    Brief Γ (fun x => Emit.rank (a x) (i x)) := by
  have hw : Short Γ (fun x => Emit.rank (a x) (i x)) :=
    ht.short.mono (fun _ => rank_bound ..)
  refine ⟨?_,hw⟩
  unfold Emit.rank below
  refine ht.num.finSum ht.short _ (hw.larger Γ.le) ?_
  intro Y Δ f p j hj
  have hl := Coded.letter (e:=fun _ => Equiv.refl (Fin 2)) (u:=fun y => a (f y))
    (ha.scope p) (ht.scope p) (.const 2) (i:=j) hj
  exact (hj.less (hi.scope p)).choose hl.num (.const 0)

theorem pop (ha : Coded Γ (fun x => binary (t x)) a) (ht : Brief Γ t) :
    Brief Γ (fun x => Emit.pop (a x)) :=
  (ha.rank ht ht.num).congr (fun _ => rank_all _)

theorem support {i : ∀ x, Fin (2^t x)} (hi : Quick Γ (fun x => (i x).val)) :
    Coded Γ (fun x => binary (t x)) (fun x => (binary (t x)).symm (i x)) :=
  hi.congr (fun x => congrArg Fin.val ((binary (t x)).apply_symm_apply (i x)).symm)

end Coded
end BSV2.Appendix.Gen.Emit
