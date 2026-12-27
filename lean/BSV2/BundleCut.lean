import BSV2.BundleSlots

/-! A prefix cut of the sorted factorization. The two factors have
disjoint ordered prime sets, including at either empty endpoint. -/
namespace BSV2.Bundle
open Finset Mixed Boundary
variable {v P U p q d c : ℕ}

structure Cut (v P U : ℕ) : Prop where
  left : 0 < P
  right : 0 < U
  mul : P*U=v
  lt : ∀ p ∈ P.primeFactors, ∀ q ∈ U.primeFactors, p < q

theorem prefix_factors (v p : ℕ) (hq : q ∈ (prefixProd v p).primeFactors) : q ≤ p := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  rw [prefixProd] at hd
  obtain ⟨r,hr,hd'⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have hm := mem_filter.mp hr
  exact (Nat.le_of_dvd (Nat.prime_of_mem_primeFactors hm.1).pos (hp.dvd_of_dvd_pow hd')).trans hm.2

theorem suffix_factors (v p : ℕ) (hq : q ∈ (tailProd v p).primeFactors) : p < q := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  exact lt_of_not_ge fun h => hp.coprime_iff_not_dvd.mp (tail_coprime_all v hp.pos h) hd

theorem cut_at (hv : 0<v) (p : ℕ) : Cut v (prefixProd v p) (tailProd v p) :=
  ⟨prefix_pos ..,tail_pos ..,prefix_mul_tail hv p,fun _ hp _ hq =>
    lt_of_le_of_lt (prefix_factors v p hp) (suffix_factors v p hq)⟩

namespace Cut
theorem pos (h : Cut v P U) : 0<v := (Nat.mul_pos h.left h.right).trans_eq h.mul

theorem coprime (h : Cut v P U) : P.Coprime U := by
  apply Nat.coprime_of_dvd
  exact fun q hq hp hu => (h.lt q (Nat.mem_primeFactors.mpr ⟨hq,hp,h.left.ne'⟩)
    q (Nat.mem_primeFactors.mpr ⟨hq,hu,h.right.ne'⟩)).false

theorem tau_eq (h : Cut v P U) : tau v = tau P * tau U := by
  rw [← h.mul,tau_mul h.coprime]

theorem disjoint (h : Cut v P U) (hp : p ∈ P.primeFactors) (hu : p ∈ U.primeFactors) :
    False := (h.lt _ hp _ hu).false

theorem first (h : Cut v P U) (hp : p ∈ P.primeFactors) : v.factorization p=P.factorization p := by
  have hq : ¬p ∣ U := fun hd => h.disjoint hp
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hd,h.right.ne'⟩)
  rw [← h.mul,Nat.factorization_mul h.left.ne' h.right.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hq,Nat.add_zero]

theorem second (h : Cut v P U) (hp : p ∈ U.primeFactors) : v.factorization p=U.factorization p := by
  have hq : ¬p ∣ P := fun hd => h.disjoint
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hd,h.left.ne'⟩) hp
  rw [← h.mul,Nat.factorization_mul h.left.ne' h.right.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hq,Nat.zero_add]

theorem factor_list (h : Cut v P U) :
    v.primeFactors.sort (· ≤ ·) = P.primeFactors.sort (· ≤ ·) ++ U.primeFactors.sort (· ≤ ·) := by
  have h₁ := pairwise_sort P.primeFactors (· ≤ ·)
  have h₂ := pairwise_sort U.primeFactors (· ≤ ·)
  have hs := fun p hp q hq => (h.lt p ((mem_sort (· ≤ ·)).mp hp)
    q ((mem_sort (· ≤ ·)).mp hq)).le
  apply List.Perm.eq_of_pairwise' (pairwise_sort _ (· ≤ ·)) (List.pairwise_append.mpr ⟨h₁,h₂,hs⟩)
  have he := List.nodup_append.mpr ⟨sort_nodup P.primeFactors (· ≤ ·),
    sort_nodup U.primeFactors (· ≤ ·),fun _ hp _ hq =>
      (h.lt _ ((mem_sort _).mp hp) _ ((mem_sort _).mp hq)).ne⟩
  apply (List.perm_ext_iff_of_nodup (sort_nodup ..) he).mpr
  intro a
  simp only [List.mem_append,mem_sort,← h.mul,Nat.primeFactors_mul h.left.ne' h.right.ne',mem_union]

theorem axes_eq (h : Cut v P U) : axes v = axes P ++ axes U := by
  unfold axes
  rw [h.factor_list,List.map_append]
  apply congrArg₂ (· ++ ·)
  · exact List.map_congr_left fun p hp => by rw [h.first ((mem_sort _).mp hp)]
  · exact List.map_congr_left fun p hp => by rw [h.second ((mem_sort _).mp hp)]

end Cut
end BSV2.Bundle
