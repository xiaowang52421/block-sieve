import BSV2.BoundarySegments

/-!
Recovering the prime data from segmented visits. When the two intervals
overlap, one chooses either copy (or takes membership in their union).
The counting bound has already paid for traversing both progressions.
-/
namespace BSV2.Boundary
open Finset
variable {n m W H v p q : ℕ}

def observed (n m W H v p : ℕ) :=
  (powersAt n H p).countP fun a =>
    decide (v ∈ segment (n-W) n (p^a) ∨ v ∈ segment 0 m (p^a))

theorem visited_iff (hv : v ∈ V n m W) {d : ℕ} (hd : 0 < d) :
    (v ∈ segment (n-W) n d ∨ v ∈ segment 0 m d) ↔ d ∣ v := by
  rw [mem_segment hd,mem_segment hd]
  constructor
  · exact fun h => h.elim (·.2.2) (·.2.2)
  · intro h
    rcases mem_union.mp hv with h'|h'
    · exact Or.inl ⟨(mem_Ioc.mp h').1,(mem_Ioc.mp h').2,h⟩
    · exact Or.inr ⟨(mem_Icc.mp h').1,(mem_Icc.mp h').2,h⟩

theorem observed_eq (hm : m=n.sqrt) (hH : H=Nat.log 2 m+1)
    (hv : v ∈ V n m W) (hp : p.Prime) :
    observed n m W H v p = v.factorization p := by
  have hvp : v ≤ p^(2*H) :=
    (v_le hm hv).trans ((product_height hm hH).le.trans (Nat.pow_le_pow_left hp.two_le _))
  rw [observed,← List.Nodup.card_eq_countP (powersAt_nodup hp.pos n H),powersAt_exact hp.pos,
      Nat.factorization_eq_card_pow_dvd _ hp,Nat.Ico_filter_pow_dvd_eq hp (v_pos hv).ne' hvp]
  congr 1
  ext a
  rw [mem_filter,mem_filter,mem_filter,visited_iff hv (Nat.pow_pos hp.pos)]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
    ⟨⟨h.1,(Nat.le_of_dvd (v_pos hv) h.2).trans (v_le hm hv)⟩,h.2⟩⟩

def observedProduct (n m W H v : ℕ) :=
  ∏ p ∈ prePrimes m, p ^ observed n m W H v p

def cofactor (n m W H v : ℕ) := v / observedProduct n m W H v

theorem observedProduct_eq (hm : m=n.sqrt) (hH : H=Nat.log 2 m+1)
    (hv : v ∈ V n m W) :
    observedProduct n m W H v = prefixProd v m := by
  rw [observedProduct,prePrimes_exact]
  have hsub : v.primeFactors.filter (· ≤ m) ⊆ m.primesLE := by
    intro p h
    exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp h).2,Nat.prime_of_mem_primeFactors (mem_filter.mp h).1⟩
  calc
    _ = ∏ p ∈ m.primesLE, p ^ v.factorization p :=
      prod_congr rfl fun p hp => congrArg (p ^ ·) (observed_eq hm hH hv (Nat.mem_primesLE.mp hp).2)
    _ = _ := by
      symm
      refine prod_subset hsub fun p hp hn => ?_
      obtain ⟨hpm,hp⟩ := Nat.mem_primesLE.mp hp
      have hd : ¬p ∣ v := fun h =>
        hn (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,h,(v_pos hv).ne'⟩,hpm⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero]

theorem cofactor_eq (hm : m=n.sqrt) (hH : H=Nat.log 2 m+1)
    (hv : v ∈ V n m W) : cofactor n m W H v = tailProd v m := by
  rw [cofactor,observedProduct_eq hm hH hv,tail_div (v_pos hv)]

theorem tail_unique (hv : v < (m+1)*(m+1)) (hp : p ∈ v.primeFactors) (hmp : m < p) :
    tailProd v m = p ∧ v.factorization p = 1 := by
  let s := v.primeFactors.filter fun q => ¬q ≤ m
  have hsp : p ∈ s := mem_filter.mpr ⟨hp,hmp.not_ge⟩
  have hmass : ∑ q ∈ s, v.factorization q ≤ 1 := unvisited_count_le hv
  have hc : s.card ≤ 1 := by
    rw [card_eq_sum_ones]
    exact (sum_le_sum fun _ h => factorization_pos (mem_filter.mp h).1).trans hmass
  have heq : s = {p} := by
    ext q
    rw [mem_singleton]
    exact ⟨fun h => card_le_one.mp hc q h p hsp,fun he => he ▸ hsp⟩
  rw [heq,sum_singleton] at hmass
  have he : v.factorization p = 1 := Nat.le_antisymm hmass (factorization_pos hp)
  refine ⟨?_,he⟩
  change (∏ q ∈ s, q^(v.factorization q)) = p
  rw [heq,prod_singleton,he,pow_one]

theorem cofactor_cases (hm : m=n.sqrt) (hH : H=Nat.log 2 m+1)
    (hv : v ∈ V n m W) :
    cofactor n m W H v = 1 ∨
      (cofactor n m W H v ∈ v.primeFactors ∧ m < cofactor n m W H v ∧
        v.factorization (cofactor n m W H v) = 1) := by
  rw [cofactor_eq hm hH hv]
  by_cases h : ∃ p ∈ v.primeFactors, m < p
  · obtain ⟨p,hp,hmp⟩ := h
    obtain ⟨he,ha⟩ := tail_unique (v_below_square hm hv) hp hmp
    rw [he]
    exact Or.inr ⟨hp,hmp,ha⟩
  · left
    unfold tailProd
    apply prod_eq_one
    intro p hp
    obtain ⟨hp,hpm⟩ := mem_filter.mp hp
    exact (h ⟨p,hp,Nat.lt_of_not_ge hpm⟩).elim

def recoveredPrimes (n m W H v : ℕ) :=
  ((prePrimes m).filter fun p => 0 < observed n m W H v p) ∪
    (if 1 < cofactor n m W H v then {cofactor n m W H v} else ∅)

theorem recoveredPrimes_eq (hm : m=n.sqrt) (hH : H=Nat.log 2 m+1)
    (hv : v ∈ V n m W) : recoveredPrimes n m W H v = v.primeFactors := by
  ext p
  rw [recoveredPrimes,prePrimes_exact,mem_union,mem_filter,Nat.mem_primesLE]
  constructor
  · rintro (⟨⟨_,hp⟩,ha⟩|hc)
    · rw [observed_eq hm hH hv hp] at ha
      have hd : p ∣ v := by
        by_contra h
        exact ha.ne' (Nat.factorization_eq_zero_of_not_dvd h)
      exact Nat.mem_primeFactors.mpr ⟨hp,hd,(v_pos hv).ne'⟩
    · split at hc
      · rw [mem_singleton] at hc
        rw [hc]
        exact ((cofactor_cases hm hH hv).resolve_left (by omega)).1
      · exact (notMem_empty _ hc).elim
  · intro hp
    by_cases hpm : p ≤ m
    · have hpr := Nat.prime_of_mem_primeFactors hp
      exact Or.inl ⟨⟨hpm,hpr⟩,(observed_eq hm hH hv hpr).symm ▸ factorization_pos hp⟩
    · have hmp := Nat.lt_of_not_ge hpm
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      right
      rw [cofactor_eq hm hH hv,(tail_unique (v_below_square hm hv) hp hmp).1,
          ite_eq_left (show 1 < p from hp2),mem_singleton]

end BSV2.Boundary
