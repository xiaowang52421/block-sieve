import BSV2.BundleCut

/-! Indices along a cut are concatenated in mixed radix. Divisors
of the tail select whole rows in the word representation. -/
namespace BSV2.Bundle
open Finset Mixed Boundary BlockSieve.Digits ArithmeticFunction
variable {v P U p q d c n a : ℕ}

theorem index_append (xs ys : Axes) (d : ℕ) :
    index (xs++ys) d = index xs d + volume xs * index ys d := by
  induction xs with
  | nil => simp [volume,radices,index]
  | cons t xs ih =>
    obtain ⟨p,r⟩ := t
    rw [List.cons_append,index,index,volume_cons,ih]
    ring

theorem index_empty (h : ∀ p ∈ P.primeFactors, ¬ p ∣ d) :
    index (axes P) d = 0 := by
  have aux (xs : Axes) (hh : ∀ t ∈ xs, ¬ t.1 ∣ d) : index xs d = 0 := by
    induction xs with
    | nil => rfl
    | cons t xs ih =>
      obtain ⟨p,r⟩ := t
      have hp : ¬ p ∣ d := hh (p,r) (List.mem_cons_self ..)
      rw [index,ih (fun t ht => hh t (List.mem_cons_of_mem _ ht)),
        Nat.factorization_eq_zero_of_not_dvd hp,Nat.mul_zero,Nat.add_zero]
  apply aux
  intro t ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  exact h _ ((mem_sort _).mp hp)

theorem value_index (hd : d ∈ v.divisors) : value (axes v) (index (axes v) d) = d := by
  obtain ⟨i,hi,rfl⟩ := divisor_value hd
  rw [index_value (valid_axes v) hi]

theorem omega_le (hd : d ∈ v.divisors) : cardFactors d ≤ cardFactors v := by
  have hc := Nat.pos_of_mem_divisors (dual_divisor hd)
  have he := cardFactors_mul (Nat.pos_of_mem_divisors hd).ne' hc.ne'
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)] at he
  exact le_of_le_of_eq (Nat.le_add_right ..) he.symm

namespace Cut
theorem member (h : Cut v P U) (hd : d ∈ P.divisors) (hc : c ∈ U.divisors) :
    c*d ∈ v.divisors := by
  rw [Nat.mul_comm,← h.mul]
  exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hd)
    (Nat.dvd_of_mem_divisors hc),(Nat.mul_pos h.left h.right).ne'⟩

theorem index_eq (h : Cut v P U) (hd : d ∈ P.divisors) (hc : c ∈ U.divisors) :
    index (axes v) (c*d) = index (axes U) c * tau P + index (axes P) d := by
  have hp : index (axes P) c=0 := index_empty (fun p hp hv =>
    h.disjoint hp (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      hv.trans (Nat.dvd_of_mem_divisors hc),h.right.ne'⟩))
  have hu : index (axes U) d=0 := index_empty (fun p hp hv =>
    h.disjoint (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      hv.trans (Nat.dvd_of_mem_divisors hd),h.left.ne'⟩) hp)
  have h₁ := Nat.pos_of_mem_divisors hc
  have h₂ := Nat.pos_of_mem_divisors hd
  rw [h.axes_eq,index_append,index_mul _ h₁ h₂,index_mul _ h₁ h₂,hp,hu,volume_eq h.left,
    Nat.zero_add,Nat.add_zero,Nat.mul_comm,Nat.add_comm]
  rfl

theorem sum {E : Type*} [AddCommMonoid E] (h : Cut v P U) (f : ℕ → E) :
    ∑ x ∈ v.divisors, f x = ∑ c ∈ U.divisors, ∑ d ∈ P.divisors, f (c*d) := by
  let S := U.divisors ×ˢ P.divisors
  let g := fun x : ℕ × ℕ => x.1*x.2
  have hi : S.image g = v.divisors := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨⟨c,d⟩,he,rfl⟩
      exact h.member (mem_product.mp he).2 (mem_product.mp he).1
    · intro hx
      have hd := Nat.dvd_of_mem_divisors hx
      rw [← h.mul] at hd
      obtain ⟨d,c,hd,hc,he⟩ := Nat.dvd_mul.mp hd
      exact ⟨(c,d),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hc,h.right.ne'⟩,
        Nat.mem_divisors.mpr ⟨hd,h.left.ne'⟩⟩,(Nat.mul_comm _ _).trans he⟩
  have hn : Set.InjOn g ↑S := by
    apply card_image_iff.mp
    rw [hi,show S=U.divisors ×ˢ P.divisors from rfl,card_product,Nat.mul_comm]
    exact h.tau_eq
  rw [← hi,sum_image hn]
  exact sum_product U.divisors P.divisors (fun t => f (t.1*t.2))

end Cut
end BSV2.Bundle
