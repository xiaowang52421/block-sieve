import BSV2.Spectral

/-! Coefficient identities allowing arbitrary collisions between labels. -/
namespace BSV2
open Finset
variable {R E : Type*} [CommRing R] [CommRing E]

def collect {ι : Type*} (I : Finset ι) (a : ι → ℕ) (f : ι → E) (u : ℕ) :=
  ∑ x ∈ I, if a x=u then f x else 0

theorem collect_eq_bins (I : Finset ℕ) (a : ℕ → ℕ) (f : ℕ → E) :
    collect I a f = bins I a f :=
  funext (fun _ => (sum_filter _ _).symm)

theorem collect_product {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (a : ι → ℕ) (b : κ → ℕ) (f : ι → E) (g : κ → E) :
    plusMul (collect I a f) (collect J b g) =
      collect (I ×ˢ J) (fun z => a z.1+b z.2) (fun z => f z.1 * g z.2) := by
  funext u
  unfold plusMul collect
  rw [sum_product]
  simp only [sum_mul]
  simp only [mul_sum]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases h : a x ≤ u
  · rw [sum_eq_single_of_mem (a x) (mem_range.mpr (Nat.lt_succ_of_le h))]
    · have he : b y = u - a x ↔ a x + b y = u := by omega
      simp [he]
    · intro i _ hi
      simp [Ne.symm hi]
  · have he : a x + b y ≠ u := by omega
    rw [ite_eq_right he]
    exact sum_eq_zero fun i hi => by
      have hn : a x ≠ i := by have := mem_range.mp hi; omega
      simp [hn]

/-- A linear final functional may depend on the addressed coefficient. -/
theorem collect_linear {ι : Type*} (I : Finset ι) (a : ι → ℕ) (f : ι → E) (M : ℕ)
    (L : ℕ → E → R) (zero : ∀ i, L i 0 = 0)
    (hsum : ∀ i (g : ι → E), L i (∑ x ∈ I, g x) = ∑ x ∈ I, L i (g x))
    (ha : ∀ x ∈ I, a x < M) :
    (∑ i ∈ range M, L i (collect I a f i)) = ∑ x ∈ I, L (a x) (f x) := by
  unfold collect
  simp only [hsum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_eq_single_of_mem (a x) (mem_range.mpr (ha _ hx))]
  · rw [ite_eq_left rfl]
  · intro i _ hi
    rw [ite_eq_right (Ne.symm hi),zero]

theorem apply_triple {ι : Type*} (I : Finset ι) (a b c : ι → ℕ)
    (f g z : ι → E) (M : ℕ) (L : ℕ → E → R)
    (zero : ∀ i, L i 0 = 0)
    (hsum : ∀ i (g : (ι × ι) × ι → E),
      L i (∑ x ∈ (I ×ˢ I) ×ˢ I, g x) = ∑ x ∈ (I ×ˢ I) ×ˢ I, L i (g x))
    (ha : ∀ x ∈ I, a x < M) (hb : ∀ x ∈ I, b x < M) (hc : ∀ x ∈ I, c x < M) :
    (∑ i ∈ range (3*M), L i (plusMul (plusMul (collect I a f) (collect I b g))
      (collect I c z) i)) =
      ∑ x ∈ I, ∑ y ∈ I, ∑ t ∈ I, L (a x + b y + c t) (f x * g y * z t) := by
  rw [collect_product,collect_product,collect_linear _ _ _ _ _ zero hsum]
  · rw [sum_product, sum_product]
  · intro p hp
    obtain ⟨hxy,ht⟩ := mem_product.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have h1 := ha _ hx
    have h2 := hb _ hy
    have h3 := hc _ ht
    omega

end BSV2

