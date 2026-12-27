import BSV2.BundleReverse
import BSV2.RAMBurstTime

/-! The depth-first schedule uses the same children as the counting
proof. Each node is paid for once. The local bound controls the number
of doubling rounds, while the global sum uses the finer traversal bound. -/
namespace BSV2.Bundle
open Finset Boundary
variable {n v i c k : ℕ}

def primesDown (v : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => prime v (i+1) :: primesDown v i

theorem down_spec (hi : i ≤ degree v) :
    (primesDown v i).Pairwise (· > ·) ∧
    ∀ q, q ∈ primesDown v i ↔ q ∈ v.primeFactors ∧ q ≤ prime v i := by
  induction i with
  | zero =>
    refine ⟨List.Pairwise.nil,fun q => ?_⟩
    rw [prime_zero,primesDown]
    refine iff_of_false (List.not_mem_nil) ?_
    rintro ⟨hq,h⟩
    exact (Nat.prime_of_mem_primeFactors hq).pos.not_ge h
  | succ i ih =>
    obtain ⟨hp,hl,hn⟩ := prime_next hi
    obtain ⟨hs,he⟩ := ih (by omega)
    rw [primesDown,List.pairwise_cons]
    refine ⟨⟨fun q hq => (he q |>.mp hq).2.trans_lt hl,hs⟩,fun q => ?_⟩
    rw [List.mem_cons,he]
    constructor
    · rintro (rfl|⟨hq,h⟩)
      · exact ⟨hp,le_rfl⟩
      · exact ⟨hq,h.trans hl.le⟩
    · rintro ⟨hq,h⟩
      exact (le_or_gt q (prime v i)).elim (fun e => Or.inr ⟨hq,e⟩)
        (fun e => Or.inl (le_antisymm h (hn q hq e)))

theorem descending_eq (hi : i ≤ degree v) :
    primesDown v i = descending v (prime v i) := by
  obtain ⟨hp,he⟩ := down_spec hi
  unfold descending
  refine List.Perm.eq_of_pairwise' (hp.imp (fun h => le_of_lt h)) (pairwise_sort ..) ?_
  apply (List.perm_ext_iff_of_nodup (hp.imp (fun h => ne_of_gt h)) (sort_nodup ..)).mpr
  intro a
  rw [he,mem_sort,mem_filter]

def visits (n v i c : ℕ) := 1+extraNodes n.sqrt v (primesDown v i) c

theorem visits_pos (n v i c : ℕ) : 0 < visits n v i c := Nat.add_pos_left Nat.one_pos _

theorem visits_step (h : c ≤ n.sqrt ∧ n.sqrt < c * part v (i+1)) :
    visits n v (i+1) c = 1 + ∑ j ∈ range (exponent v (i+1)+1),
      visits n v i (c*prime v (i+1)^j) := by
  unfold part at h
  rw [visits,primesDown,extraNodes,ite_eq_left h]
  rfl

theorem visits_stop (h : ¬(c ≤ n.sqrt ∧ n.sqrt < c * part v i)) : visits n v i c = 1 := by
  cases i with
  | zero => rfl
  | succ i => unfold part at h; rw [visits,primesDown,extraNodes,ite_eq_right h]

theorem tau_step (hi : i < degree v) :
    tau (part v (i+1)) = tau (part v i)*(exponent v (i+1)+1) := by
  rw [part_step hi,((part_after hi).cut _).tau_eq,tau_prime_power (part_after hi).prime]

theorem visits_bound (n c : ℕ) (hi : i ≤ degree v) :
    visits n v i c + 1 ≤ 2*tau (part v i) := by
  induction i generalizing c with
  | zero => rw [part_zero,tau_one]; exact le_rfl
  | succ i ih =>
    by_cases h : c ≤ n.sqrt ∧ n.sqrt < c * part v (i+1)
    · have hk := exponent_pos hi
      have hh := sum_le_sum (s:=range (exponent v (i+1)+1))
        (fun j _ => ih (c*prime v (i+1)^j) (by omega))
      rw [sum_add_distrib,sum_const,sum_const,card_range,smul_eq_mul,smul_eq_mul,mul_one] at hh
      rw [visits_step h,tau_step hi]
      nlinarith only [hh,hk]
    · rw [visits_stop h]
      exact Nat.mul_le_mul_left 2 (tau_pos (prefix_pos ..))

end BSV2.Bundle
