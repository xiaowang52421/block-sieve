import BSV2.BoundaryPrefix

/-!
The concrete packet recursion. At a crossing every value j=0,...,a is visited.
An injective map at one level bounds the total number of recursive visits
without a per-depth duplication factor.
-/
namespace BSV2.Boundary
open Finset

variable {n m W H ell v p c : ℕ}

theorem prefix_before (hp : p ∈ v.primeFactors) :
    prefixProd v p = p^(v.factorization p) * prefixProd v (p-1) := by
  have hpos := (Nat.prime_of_mem_primeFactors hp).pos
  exact prefix_next hp (by omega) (by intro r _ h; omega)

theorem tail_before (hv : 0 < v) (hp : p ∈ v.primeFactors) :
    tailProd v (p-1) = tailProd v p * p^(v.factorization p) := by
  apply Nat.eq_of_mul_eq_mul_left (prefix_pos v (p-1))
  rw [prefix_mul_tail hv]
  calc
    _ = prefixProd v p * tailProd v p := (prefix_mul_tail hv p).symm
    _ = _ := by rw [prefix_before hp]; ac_rfl

theorem child_factor (hv : 0 < v) (hp : p ∈ v.primeFactors) (hc : c ∈ tailDivisors v p)
    (j : ℕ) : (c*p^j).factorization p = j := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpos := Nat.pos_of_mem_divisors hc
  rw [tailDivisors_eq hv] at hc
  have hcop : p.Coprime c :=
    Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_divisors hc) (tail_coprime_all _ hpr.pos le_rfl)
  rw [Nat.factorization_mul hpos.ne' (pow_ne_zero _ hpr.ne_zero), Finsupp.add_apply,
      hpr.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (hpr.coprime_iff_not_dvd.mp hcop), zero_add]

def children (m v p : ℕ) : Finset (ℕ × ℕ) :=
  crossings m v p ×ˢ range (v.factorization p+1)

def child (p : ℕ) (x : ℕ × ℕ) : ℕ := x.1 * p ^ x.2

theorem child_inj (m : ℕ) (hv : 0 < v) (hp : p ∈ v.primeFactors) :
    Set.InjOn (child p) ↑(children m v p) := by
  rintro ⟨c,j⟩ hx ⟨d,k⟩ hy he
  have hxc : c ∈ tailDivisors v p := (mem_filter.mp (mem_product.mp hx).1).1
  have hyd : d ∈ tailDivisors v p := (mem_filter.mp (mem_product.mp hy).1).1
  change c*p^j = d*p^k at he
  have heq : j=k := by
    calc
      j = (c*p^j).factorization p := (child_factor hv hp hxc _).symm
      _ = (d*p^k).factorization p := by rw [he]
      _ = k := child_factor hv hp hyd _
  subst k
  have hpos := (Nat.prime_of_mem_primeFactors hp).pos
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hpos _) he) rfl

theorem child_subset (m : ℕ) (hv : 0 < v) (hp : p ∈ v.primeFactors) :
    (children m v p).image (child p) ⊆ tailDivisors v (p-1) := by
  intro z hz
  obtain ⟨⟨c,j⟩,hm,rfl⟩ := mem_image.mp hz
  obtain ⟨hc,hj⟩ := mem_product.mp hm
  have hxc : c ∈ tailDivisors v p := (mem_filter.mp hc).1
  have hle : j ≤ v.factorization p := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [tailDivisors_eq hv] at hxc ⊢
  rw [Nat.mem_divisors]
  refine ⟨?_,(tail_pos ..).ne'⟩
  rw [tail_before hv hp]
  exact Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hxc) (Nat.pow_dvd_pow p hle)

/-- Extra nodes, excluding the root itself. The list is processed from
largest prime to smallest and all children are visited, even the zero ones. -/
def extraNodes (m v : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p::ps, c =>
    if c ≤ m ∧ m < c * prefixProd v p then
      ∑ j ∈ range (v.factorization p+1), (1 + extraNodes m v ps (c*p^j))
    else 0

theorem extra_nodes_step (m : ℕ) (hv : 0 < v) (hp : p ∈ v.primeFactors) (ps : List ℕ) :
    (∑ c ∈ tailDivisors v p, extraNodes m v (p::ps) c) ≤
      (v.factorization p+1) * (crossings m v p).card +
       ∑ c ∈ tailDivisors v (p-1), extraNodes m v ps c := by
  have he : (∑ c ∈ tailDivisors v p, extraNodes m v (p::ps) c) =
      ∑ x ∈ children m v p, (1 + extraNodes m v ps (child p x)) := by
    rw [children, sum_product]
    simp only [extraNodes, child, crossings, sum_filter]
  have hc : (children m v p).card = (v.factorization p+1)*(crossings m v p).card := by
    rw [children, card_product, card_range, mul_comm]
  rw [he, sum_add_distrib, ← card_eq_sum_ones, hc, ← sum_image (child_inj m hv hp)]
  exact Nat.add_le_add_left (sum_le_sum_of_subset (child_subset m hv hp)) _

def partialCharge (m v p : ℕ) : ℕ :=
  ∑ q ∈ v.primeFactors with q ≤ p, (v.factorization q+1) * (crossings m v q).card

theorem partialCharge_le (m v p : ℕ) : partialCharge m v p ≤ splitChildren m v :=
  sum_le_sum_of_subset (filter_subset _ _)

theorem partialCharge_step (m : ℕ) (hp : p ∈ v.primeFactors) :
    partialCharge m v p =
      (v.factorization p+1) * (crossings m v p).card + partialCharge m v (p-1) := by
  have hpos := (Nat.prime_of_mem_primeFactors hp).pos
  have he : v.primeFactors.filter (· ≤ p) = insert p (v.primeFactors.filter (· ≤ p-1)) := by
    ext r
    simp only [mem_insert,mem_filter]
    constructor
    · rintro ⟨hr,h⟩
      by_cases her : r=p
      · exact Or.inl her
      · exact Or.inr ⟨hr,by omega⟩
    · rintro (rfl | ⟨hr,h⟩)
      · exact ⟨hp,le_rfl⟩
      · exact ⟨hr,by omega⟩
  have hno : p ∉ v.primeFactors.filter (· ≤ p-1) := by
    intro h
    have := (mem_filter.mp h).2
    omega
  unfold partialCharge
  rw [he,sum_insert hno]

theorem list_extra_le (m : ℕ) (hv : 0 < v) (ps : List ℕ)
    (hord : ps.Pairwise (· > ·)) (hcover : ∀ q, q ∈ ps ↔ q ∈ v.primeFactors ∧ q ≤ p) :
    (∑ c ∈ tailDivisors v p, extraNodes m v ps c) ≤ partialCharge m v p := by
  induction ps generalizing p with
  | nil => simp [extraNodes]
  | cons q ps ih =>
    obtain ⟨hmax,hord⟩ := List.pairwise_cons.mp hord
    obtain ⟨hq,hqp⟩ := (hcover q).mp (by simp)
    have hqpos := (Nat.prime_of_mem_primeFactors hq).pos
    have he : v.primeFactors.filter (· ≤ p) = v.primeFactors.filter (· ≤ q) := by
      refine filter_congr ?_
      intro r hr
      constructor
      · intro h
        have hmem := (hcover r).mpr ⟨hr,h⟩
        rcases List.mem_cons.mp hmem with he | hh
        · exact he.le
        · exact (hmax r hh).le
      · exact fun h => h.trans hqp
    have htail : tailDivisors v p = tailDivisors v q := by
      unfold tailDivisors prefixProd
      rw [he]
    have hcost : partialCharge m v p = partialCharge m v q := by
      unfold partialCharge
      rw [he]
    have hrest : ∀ r, r ∈ ps ↔ r ∈ v.primeFactors ∧ r ≤ q-1 := by
      intro r
      constructor
      · intro hr
        have hmem := (hcover r).mp (List.mem_cons_of_mem q hr)
        have := hmax r hr
        exact ⟨hmem.1,by omega⟩
      · rintro ⟨hr,hle⟩
        have hmem := (hcover r).mpr ⟨hr,by omega⟩
        exact (List.mem_cons.mp hmem).resolve_left (by omega)
    rw [htail,hcost,partialCharge_step m hq]
    exact (extra_nodes_step m hv hq ps).trans (Nat.add_le_add_left (ih hord hrest) _)

def descending (v p : ℕ) : List ℕ :=
  (v.primeFactors.filter (· ≤ p)).sort (· ≥ ·)

theorem descending_extra_le (m p : ℕ) (hv : 0 < v) :
    (∑ c ∈ tailDivisors v p, extraNodes m v (descending v p) c) ≤ splitChildren m v := by
  refine (list_extra_le m hv _ (sortedGT_sort _).pairwise ?_).trans (partialCharge_le ..)
  intro q
  simp only [mem_sort,mem_filter]

def traversalAt (m v K : ℕ) : ℕ :=
  ∑ c ∈ packetRoots v K, (1 + extraNodes m v (descending v (pivot v K)) c)

def traversal (n m W H ell : ℕ) : ℕ :=
  ∑ v ∈ regular n m W H ell, traversalAt m v (packetCap H ell)

theorem traversal_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (hw : m ≤ W) (hk : ell^6 ≤ H) :
    traversal n m W H ell ≤ 402703310 * W * ell^7 := by
  have ht : traversal n m W H ell ≤
      requestCount n m W H ell + ∑ v ∈ regular n m W H ell, splitChildren m v := by
    unfold traversal requestCount
    rw [← sum_add_distrib]
    refine sum_le_sum ?_
    intro x hx
    rw [traversalAt, sum_add_distrib, ← card_eq_sum_ones]
    exact Nat.add_le_add_left (descending_extra_le m _ (v_pos (mem_regular.mp hx).1)) _
  have h5 : ell^5 ≤ ell^7 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ ≤ _ := ht
    _ ≤ 974*W*ell^7 + 402702336*W*ell^7 := Nat.add_le_add
      (requestCount_le hm hH hell hw hk)
      ((splitChildren_sum_le hm hH hell hw).trans (Nat.mul_le_mul_left _ h5))
    _ = _ := by ring

end BSV2.Boundary
