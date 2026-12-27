import BSV2.AppendixMaskSums

/-! The prefix sum used by DAG.stack equals the lexicographic
weighted mask sum, including empty blocks and zero-weight intervals. -/
namespace BSV2.Appendix.Gen.Emit
open Finset
variable {n : ℕ}

def below (w : Fin n → ℕ) (i : ℕ) := ∑ j, if j.val < i then w j else 0

theorem below_mono (w : Fin n → ℕ) : Monotone (below w) := by
  intro i j hi
  apply sum_le_sum
  intro a _
  by_cases ha : a.val < i
  · rw [ite_eq_left ha,ite_eq_left (ha.trans_le hi)]
  · rw [ite_eq_right ha];exact Nat.zero_le _

theorem below_succ (w : Fin n → ℕ) (a : Fin n) :
    below w (a.val+1) = below w a.val + w a := by
  unfold below
  conv => rhs;rhs;rw [← Fintype.sum_ite_eq' a w]
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  by_cases h : j=a
  · subst j; simp
  · have he : j.val ≠ a.val := (Fin.ext_iff.not.mp h)
    simp only [h,ite_false,add_zero,show j.val<a.val+1 ↔ j.val<a.val by omega]

theorem start_eq (w : Fin n → ℕ) (a : Fin n) :
    DAG.start w a = below w a.val := by
  have he : (univ.filter (fun i : Fin n => i.val<a.val)) =
      univ.map (Fin.castLEEmb a.isLt.le) := by
    ext j
    rw [mem_filter,and_iff_right (mem_univ _),mem_map]
    constructor
    · exact fun h => ⟨⟨j.val,h⟩,mem_univ _,Fin.ext rfl⟩
    · rintro ⟨i,_,rfl⟩
      exact i.isLt
  rw [below,← sum_filter,he,sum_map]
  rfl

theorem owner (w : Fin n → ℕ) (a : Fin n) (i : Fin (w a)) (b : Fin n) :
    DAG.start w b ≤ (finSigmaFinEquiv (n:=w) ⟨a,i⟩).val ↔ b.val ≤ a.val := by
  rw [DAG.index_eq,start_eq,start_eq]
  constructor
  · intro h
    by_contra hlt
    have he := below_mono w (show a.val+1 ≤ b.val by omega)
    rw [below_succ] at he
    omega
  · exact fun h => (below_mono w h).trans (Nat.le_add_right ..)

def weight (w : ℕ → ℕ) (n : ℕ) (a : Fin (2^n)) := w (support n a).card

theorem support_pop (a : Fin (2^n)) : pop ((binary n).symm a) = (support n a).card := by
  obtain ⟨s,rfl⟩ := (maskOrder n).surjective a
  rw [support,Equiv.symm_apply_apply]
  change pop ((binary n).symm (binary n (littleMask n s))) = _
  rw [Equiv.symm_apply_apply,pop_mask]

theorem start_mask (w : ℕ → ℕ) (a : Fin (2^n)) :
    DAG.start (weight w n) a = prior w 0 ((binary n).symm a) := by
  rw [start_eq,below,prior,← Equiv.sum_comp (binary n).symm]
  simp only [Equiv.apply_symm_apply,zero_add,support_pop,weight]

end BSV2.Appendix.Gen.Emit
