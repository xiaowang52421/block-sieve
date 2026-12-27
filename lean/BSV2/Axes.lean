import BSV2.Algorithm
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Finset.Sort

/-! The actual prime factor axes give a bijection onto the divisors, in the order in §6. -/
namespace BSV2.Mixed
open Finset BlockSieve.Digits ArithmeticFunction
variable {v i j k p r a b : ℕ} {xs : Axes}

def axes (v : ℕ) : Axes :=
  (v.primeFactors.sort (· ≤ ·)).map (fun p => (p, v.factorization p + 1))

def volume (xs : Axes) := (radices xs).prod

def number (xs : Axes) := (xs.map (fun t => t.1^(t.2-1))).prod

/-- Linear extension of the mixed radix index to all positive arguments. -/
def index : Axes → ℕ → ℕ
  | [],_ => 0
  | (p,r)::xs,d => d.factorization p + r * index xs d

structure Valid (xs : Axes) : Prop where
  bases : basesOK (radices xs)
  primes : ∀ t ∈ xs, t.1.Prime
  unique : (xs.map Prod.fst).Nodup

theorem valid_axes (v : ℕ) : Valid (axes v) where
  bases := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    have hh := Nat.mem_primeFactors.mp ((mem_sort (· ≤ ·)).mp hp)
    exact Nat.succ_le_succ (hh.1.factorization_pos_of_dvd hh.2.2 hh.2.1)
  primes := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact Nat.prime_of_mem_primeFactors ((mem_sort (· ≤ ·)).mp hp)
  unique := by
    simp [axes, Function.comp_def]

theorem volume_eq (hv : 0 < v) : volume (axes v) = v.divisors.card := by
  rw [Nat.card_divisors hv.ne']
  unfold volume radices axes
  rw [List.map_map, ← List.prod_toFinset _ (sort_nodup _ _), sort_toFinset]
  rfl

theorem number_eq (hv : 0 < v) : number (axes v) = v := by
  unfold number axes
  rw [List.map_map, ← List.prod_toFinset _ (sort_nodup _ _), sort_toFinset]
  exact (Nat.prod_primeFactors_pow_factorization hv.ne').symm

theorem volume_cons : volume ((p,r)::xs) = r*volume xs := rfl

theorem number_cons : number ((p,r)::xs) = p^(r-1)*number xs := rfl

theorem Valid.rest (h : Valid ((p,r)::xs)) : Valid xs where
  bases := fun _ ha => h.bases _ (List.mem_cons_of_mem _ ha)
  primes := fun _ ha => h.primes _ (List.mem_cons_of_mem _ ha)
  unique := (List.nodup_cons.mp h.unique).2

theorem Valid.headPrime (h : Valid ((p,r)::xs)) : p.Prime := h.primes (p,r) (by simp)

theorem Valid.fresh (h : Valid ((p,r)::xs)) : p ∉ xs.map Prod.fst :=
  (List.nodup_cons.mp h.unique).1

theorem Valid.radix (h : Valid ((p,r)::xs)) : 2 ≤ r :=
  h.bases r (List.mem_cons_self ..)

theorem Valid.generators (h : Valid xs) : generatorsOK cardFactors xs :=
  fun _ ht => ⟨(h.primes _ ht).pos, cardFactors_apply_prime (h.primes _ ht)⟩

theorem additive : additiveDegree cardFactors :=
  ⟨cardFactors_one, fun _ _ ha hb => cardFactors_mul ha.ne' hb.ne'⟩

theorem Valid.vpos (h : Valid xs) : 0 < volume xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons t xs ih =>
    obtain ⟨p,r⟩ := t
    exact Nat.mul_pos (show 0 < r from lt_of_lt_of_le (by decide) h.radix) (ih h.rest)

theorem Valid.pos (h : Valid xs) (i : ℕ) : 0 < value xs i := eval_pos xs cardFactors h.generators i

theorem index_mul (xs : Axes) (ha : 0 < a) (hb : 0 < b) :
    index xs (a*b) = index xs a + index xs b := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨p,r⟩ := t
    rw [index, Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, ih, index, index]
    ring

theorem index_other (hp : p.Prime) (hf : p ∉ xs.map Prod.fst) :
    index xs (p^k) = 0 := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨q,r⟩ := t
    have h : p ≠ q ∧ p ∉ xs.map Prod.fst := by simpa using hf
    simp [index, hp.factorization_pow, h.1, ih h.2]

theorem factor_other (h : Valid xs) (hf : p ∉ xs.map Prod.fst) :
    (value xs i).factorization p = 0 := by
  induction xs generalizing i with
  | nil => simp [value]
  | cons t xs ih =>
    obtain ⟨q,r⟩ := t
    have hh : p ≠ q ∧ p ∉ xs.map Prod.fst := by simpa using hf
    rw [value,Nat.factorization_mul (pow_ne_zero _ h.headPrime.ne_zero) (h.rest.pos _).ne',
      Finsupp.add_apply,h.headPrime.factorization_pow,Finsupp.single_apply,ite_eq_right hh.1.symm,
      ih h.rest hh.2, Nat.zero_add]

theorem index_value (h : Valid xs) (hi : i < volume xs) : index xs (value xs i) = i := by
  induction xs generalizing i with
  | nil =>
    change i < 1 at hi
    change 0 = i
    omega
  | cons t xs ih =>
    obtain ⟨p,r⟩ := t
    have hr := h.radix
    have hp := h.headPrime
    have hi' : i/r < volume xs := (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by rw [Nat.mul_comm]; exact hi)
    rw [index, value, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (h.rest.pos _).ne',
      Finsupp.add_apply,hp.factorization_pow,Finsupp.single_eq_same,factor_other h.rest h.fresh,
      index_mul xs (Nat.pow_pos hp.pos) (h.rest.pos _),index_other hp h.fresh,
      ih h.rest hi',zero_add,add_zero, Nat.mod_add_div]

theorem value_inj (h : Valid xs) : Set.InjOn (value xs) ↑(range (volume xs)) := by
  intro i hi j hj he
  rw [← index_value h (mem_range.mp hi), ← index_value h (mem_range.mp hj), he]

theorem top_value (h : Valid xs) : value xs (volume xs - 1) = number xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨p,r⟩ := t
    have hr := h.radix
    have hh := h.rest.vpos
    have hd : (volume ((p,r)::xs)-1) / r = volume xs - 1 ∧
        (volume ((p,r)::xs)-1) % r = r-1 := by
      rw [Nat.div_mod_unique (by omega),volume_cons,Nat.mul_sub,Nat.mul_one]
      have hp := Nat.le_mul_of_pos_right r hh
      omega
    rw [value, hd.1, hd.2, ih h.rest, number_cons]

theorem complement_eq (h : Valid xs) (hi : i < volume xs) :
    value xs i * value xs (volume xs-1-i) = number xs :=
  (complement xs h.bases i hi).trans (top_value h)

theorem value_mem (hv : 0 < v) (hi : i < volume (axes v)) :
    value (axes v) i ∈ v.divisors := by
  have h := (complement_eq (valid_axes v) hi).trans (number_eq hv)
  exact Nat.mem_divisors.mpr ⟨⟨_,h.symm⟩,hv.ne'⟩

theorem image_divisors (hv : 0 < v) :
    (range (volume (axes v))).image (value (axes v)) = v.divisors := by
  apply eq_of_subset_of_card_le
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact value_mem hv (mem_range.mp hi)
  · rw [card_image_iff.mpr (value_inj (valid_axes v)),card_range,volume_eq hv]

theorem sum_divisors {R : Type*} [AddCommMonoid R] (hv : 0 < v) (f : ℕ → R) :
    ∑ i ∈ range (volume (axes v)), f (value (axes v) i) = ∑ d ∈ v.divisors, f d := by
  rw [← image_divisors hv, sum_image (value_inj (valid_axes v))]

theorem value_complement (hv : 0 < v) (hi : i < volume (axes v)) :
    value (axes v) (volume (axes v)-1-i) = v / value (axes v) i := by
  apply Nat.eq_of_mul_eq_mul_left ((valid_axes v).pos i)
  rw [complement_eq (valid_axes v) hi, number_eq hv,
    Nat.mul_div_cancel' (Nat.mem_divisors.mp (value_mem hv hi)).1]

end BSV2.Mixed

