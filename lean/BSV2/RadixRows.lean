import BSV2.RadixSparse

/-! Splitting a sparse polynomial at multiples of W. The powers inside
each word and the row numbers are extracted arithmetically. -/
namespace BSV2.Radix
open Finset
variable {ι : Type*} {R K W q : ℕ} {s : Finset ι} {x y e : ι → ℕ}

def chunk (R W : ℕ) (s : Finset ι) (x e : ι → ℕ) (a : ℕ) :=
  sparse R s (fun i => if e i/W=a then x i else 0) (fun i => e i%W)

def mass (W : ℕ) (x y e : ι → ℕ) (q : ℕ) (p : ι × ι) :=
  if e p.1/W+e p.2/W=q then x p.1*y p.2 else 0

def degree (W : ℕ) (e : ι → ℕ) (p : ι × ι) := e p.1%W + e p.2%W
def exactRow (R W : ℕ) (s : Finset ι) (x y e : ι → ℕ) (q : ℕ) :=
  sparse R (s ×ˢ s) (mass W x y e q) (degree W e)

def raw (K : ℕ) (f g : ℕ → ℕ) (q : ℕ) :=
  ∑ a ∈ range K, ∑ b ∈ range K, if a+b=q then f a*g b else 0

theorem expand_row (K R W q : ℕ) (s : Finset ι) (x y e : ι → ℕ) :
    raw K (chunk R W s x e) (chunk R W s y e) q =
      ∑ p ∈ s ×ˢ s, ∑ a ∈ range K, ∑ b ∈ range K,
        if a+b=q then ((if e p.1/W=a then x p.1 else 0)*(if e p.2/W=b then y p.2 else 0))*
          R^degree W e p else 0 := by
  unfold raw chunk
  simp_rw [sparse_mul,sparse]
  rw [sum_comm (s:=s ×ˢ s)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_ite_irrel,sum_const_zero]
  rfl

theorem sum_cell (x y z a b : ℕ) (ha : a<K) (hb : b<K) (q : ℕ) :
    (∑ u ∈ range K, ∑ v ∈ range K,
      if u+v=q then ((if a=u then x else 0)*(if b=v then y else 0))*z else 0) =
      (if a+b=q then x*y else 0)*z := by
  rw [sum_eq_single_of_mem a (mem_range.mpr ha)]
  · rw [sum_eq_single_of_mem b (mem_range.mpr hb)]
    · simp only [↓reduceIte,ite_mul,zero_mul]
    · intro v _ hv
      simp [Ne.symm hv]
  · intro u _ hu
    simp [Ne.symm hu]

theorem raw_eq (hW : 0<W) (he : ∀ i ∈ s, e i < K*W) (R q : ℕ) (x y : ι → ℕ) :
    raw K (chunk R W s x e) (chunk R W s y e) q = exactRow R W s x y e q := by
  rw [expand_row]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  exact sum_cell _ _ _ _ _ ((Nat.div_lt_iff_lt_mul hW).mpr (he _ ha))
    ((Nat.div_lt_iff_lt_mul hW).mpr (he _ hb)) _

theorem mass_le (s : Finset ι) (x y e : ι → ℕ) (q W : ℕ) :
    ∑ p ∈ s ×ˢ s, mass W x y e q p ≤ (∑ i ∈ s, x i)*(∑ i ∈ s, y i) := by
  rw [sum_mul_sum,sum_product]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simp only [mass]
  split <;> omega

end BSV2.Radix
