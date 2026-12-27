import BSV2.BundleRank

/-! Ordered factor pairs correspond to unique rows, even when the
cutoff is a prime missing from the new integer. -/
namespace BSV2.Bundle
open Finset Boundary RAM.Factors
variable {v P U p q i k c d : ℕ}

theorem same_before (h : rank v p = rank v q) : before v p = before v q := by
  rcases le_total p q with hp|hp
  · exact eq_of_subset_of_card_le (fun _ ha =>
      mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans hp⟩) h.ge
  · symm
    exact eq_of_subset_of_card_le (fun _ ha =>
      mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans hp⟩) h.le

theorem part_rank (v k : ℕ) : part v (rank v k) = prefixProd v k := by
  have he := same_before (rank_prime (show rank v k ≤ degree v from rank_le ..))
  exact prod_congr he (fun _ _ => rfl)

theorem Cut.factors (h : Cut v P U) : v.primeFactors=P.primeFactors ∪ U.primeFactors := by
  rw [← h.mul,Nat.primeFactors_mul h.left.ne' h.right.ne']

theorem before_eq (hv : 0<v) (p : ℕ) : before v p=(prefixProd v p).primeFactors := by
  ext q
  have hf := (cut_at hv p).factors
  rw [before,mem_filter,hf,mem_union]
  constructor
  · rintro ⟨hp|hu,hq⟩
    · exact hp
    · exact ((suffix_factors _ _ hu).not_ge hq).elim
  · exact fun hp => ⟨Or.inl hp,prefix_factors _ _ hp⟩

theorem part_degree (hv : 0<v) (hi : i ≤ degree v) : degree (part v i) = i := by
  unfold part degree
  rw [← before_eq hv]
  exact rank_prime hi

namespace Cut

theorem before_sup (h : Cut v P U) : before v (P.primeFactors.sup id) = P.primeFactors := by
  ext q
  rw [before,mem_filter,h.factors,mem_union]
  constructor
  · rintro ⟨hq|hu,hl⟩
    · exact hq
    · have hq := (Nat.prime_of_mem_primeFactors hu).pos
      have hh : P.primeFactors.sup id ≤ q-1 :=
        Finset.sup_le_iff.mpr fun p hp => Nat.le_sub_one_of_lt (h.lt p hp q hu)
      omega
  · exact fun hp => ⟨Or.inl hp,le_sup (f:=id) hp⟩

theorem depth (h : Cut v P U) : degree P ≤ degree v :=
  card_le_card (by rw [h.factors]; exact subset_union_left)

theorem take (h : Cut v P U) : part v (degree P) = P := by
  have he : rank v (P.primeFactors.sup id) = degree P := congrArg Finset.card h.before_sup
  rw [← he,part_rank]
  change ∏ p ∈ before v (P.primeFactors.sup id), p^v.factorization p = P
  rw [h.before_sup]
  exact (prod_congr rfl fun p hp => congrArg (p^·) (h.first hp)).trans
    (Nat.prod_primeFactors_pow_factorization h.left.ne').symm

theorem drop (h : Cut v P U) : rest v (degree P) = U := by
  have h₀ := (row_cut h.pos (degree P)).mul
  rw [h.take] at h₀
  exact Nat.eq_of_mul_eq_mul_left h.left (h₀.trans h.mul.symm)

theorem restrict (h : Cut v P U) (hd : d ∣ P) (hc : c ∣ U) : Cut (d*c) d c :=
  ⟨Nat.pos_of_dvd_of_pos hd h.left,Nat.pos_of_dvd_of_pos hc h.right,rfl,
    fun p hp q hq => h.lt p (Nat.primeFactors_mono hd h.left.ne' hp) q
      (Nat.primeFactors_mono hc h.right.ne' hq)⟩

end Cut

theorem part_after (hi : i < degree v) : After (part v i) (prime v (i+1)) := by
  obtain ⟨hp,hl,_⟩ := prime_next hi
  exact ⟨prefix_pos ..,Nat.prime_of_mem_primeFactors hp,
    fun _ hr => (prefix_factors _ _ hr).trans_lt hl⟩

theorem part_step (hi : i < degree v) :
    part v (i+1) = part v i * prime v (i+1) ^ exponent v (i+1) := by
  obtain ⟨hp,hl,hn⟩ := prime_next hi
  exact (prefix_next hp hl hn).trans (Nat.mul_comm ..)

theorem rest_step (hv : 0<v) (hi : i < degree v) :
    rest v i = rest v (i+1) * prime v (i+1) ^ exponent v (i+1) := by
  apply Nat.eq_of_mul_eq_mul_left (row_cut hv i).left
  rw [(row_cut hv i).mul]
  refine (row_cut hv (i+1)).mul.symm.trans ?_
  rw [part_step hi]
  ac_rfl

end BSV2.Bundle
