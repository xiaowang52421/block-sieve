import BSV2.Axes

/-! The coefficient at code(u) contains every factorisation of d_u, exactly once. -/
namespace BSV2
open Finset
variable {R : Type*} [CommRing R]
variable {v d u i j k M : ℕ}

theorem bins_flip {I J : Finset ℕ} {A : ℕ → ℕ} (f w : ℕ → R) (h : ∀ x ∈ I, A x ∈ J) :
    (∑ i ∈ J, w i * bins I A f i) = ∑ x ∈ I, w (A x) * f x := by
  simpa only [mul_comm] using bins_pair f w h

theorem additive_coeff {I : Finset ℕ} {A : ℕ → ℕ} (f g : ℕ → R)
    (h : ∀ x ∈ I, A x < M) (hu : u < M) :
    plusMul (bins I A f) (bins I A g) u =
      ∑ x ∈ I, ∑ y ∈ I, if A x + A y = u then f x * g y else 0 := by
  let w (k : ℕ) : R := if k=u then 1 else 0
  have hz (a : ℕ → R) : ∀ i, M ≤ i → bins I A a i = 0 := by
    intro i hi
    unfold bins
    apply sum_eq_zero
    intro x hx
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
    exact ((h x hx1).not_ge (hi.trans_eq hx2.symm)).elim
  have hh : ∀ x ∈ I, A x ∈ range M := fun x hx => mem_range.mpr (h x hx)
  have eq := plusMul_pair _ _ w (le_refl (2*M)) (hz f) (hz g)
  rw [sum_eq_single_of_mem u (mem_range.mpr (by omega))] at eq
  · rw [show w u = 1 from ite_eq_left rfl, mul_one] at eq
    simp only [mul_assoc, ← mul_sum] at eq
    rw [eq,bins_pair f (fun i => ∑ j ∈ range M, bins I A g j * w (i+j)) hh]
    apply sum_congr rfl
    intro x _
    rw [bins_pair g (fun j => w (A x + j)) hh]
    simp only [w, mul_sum, mul_ite, mul_one, mul_zero]
  · intro k _ hk
    simp [w,hk]

theorem divisor_coeff (f g : ℕ → R) (hd : d ∈ v.divisors) :
    dirMul f g d =
      ∑ x ∈ v.divisors, ∑ y ∈ v.divisors, if x*y = d then f x*g y else 0 := by
  have hp := Nat.pos_of_mem_divisors hd
  have hv := Nat.mem_divisors.mp hd
  have he : d.divisors ⊆ v.divisors := fun x hx =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hx).1.trans hv.1,hv.2⟩
  unfold dirMul
  refine sum_subset_zero_on_sdiff he ?_ ?_
  · intro x hx
    exact sum_eq_zero (fun y _ => ite_eq_right (fun h =>
      (mem_sdiff.mp hx).2 (Nat.mem_divisors.mpr ⟨⟨y,h.symm⟩,hp.ne'⟩)))
  · intro x hx
    have hx' := Nat.pos_of_mem_divisors hx
    have hd := (Nat.mem_divisors.mp hx).1
    have hb := he (dual_divisor hx)
    have eq : ∀ y, x*y = d ↔ y = d/x := by
      intro y
      exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hx' (h.trans (Nat.mul_div_cancel' hd).symm),
        fun h => h ▸ Nat.mul_div_cancel' hd⟩
    simp only [eq]
    exact (sum_ite_eq_of_mem' _ _ (fun y => f x*g y) hb).symm

namespace Mixed
open BlockSieve.Digits ArithmeticFunction

variable {xs : Axes}

def code (M : ℕ) (xs : Axes) (i : ℕ) := M*i + weight (radices xs) i

theorem wt_le (h : Valid xs) (hi : i < volume xs) :
    weight (radices xs) i ≤ cardFactors (number xs) := by
  have he := eval_degree xs cardFactors additive h.generators h.bases i hi
  rw [← he, ← complement_eq h hi, cardFactors_mul (h.pos i).ne' (h.pos _).ne']
  exact Nat.le_add_right .. 

theorem code_lt (h : Valid xs) (hm : 2*cardFactors (number xs) < M) (hi : i < volume xs) :
    code M xs i < M*volume xs := by
  have hw := wt_le h hi
  unfold code
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left M hi)
  rw [Nat.mul_succ]
  omega

theorem code_iff (h : Valid xs) (hm : 2*cardFactors (number xs) < M)
    (hi : i < volume xs) (hj : j < volume xs) (hu : u < volume xs) :
    code M xs i + code M xs j = code M xs u ↔ value xs i * value xs j = value xs u := by
  have hi' := wt_le h hi
  have hj' := wt_le h hj
  have hu' := wt_le h hu
  have hp : 0 < M := by omega
  constructor
  · intro he
    unfold code at he
    have hw : weight (radices xs) i + weight (radices xs) j + M*(i+j) =
        weight (radices xs) u + M*u := by rw [Nat.mul_add]; omega
    have hd := (Nat.div_mod_unique hp).mpr
      ⟨hw, show weight (radices xs) i + weight (radices xs) j < M by omega⟩
    have he' := (Nat.div_mod_unique (d := u) hp).mpr
      ⟨rfl, show weight (radices xs) u < M by omega⟩
    have hsum := hd.1.symm.trans he'.1
    have hn := hd.2.symm.trans he'.2
    have hc : noCarry (radices xs) i j :=
      (no_carry_iff _ h.bases i j).2.mp (by rw [hsum,hn])
    rw [← value_add xs h.bases i j hc, hsum]
  · intro he
    have hx := congrArg (index xs) he
    rw [index_mul _ (h.pos i) (h.pos j), index_value h hi, index_value h hj,
      index_value h hu] at hx
    have hw := congrArg cardFactors he
    rw [cardFactors_mul (h.pos i).ne' (h.pos j).ne',
      eval_degree _ _ additive h.generators h.bases i hi,
      eval_degree _ _ additive h.generators h.bases j hj,
      eval_degree _ _ additive h.generators h.bases u hu] at hw
    unfold code
    rw [← hw, ← hx, Nat.mul_add]
    omega

def encode (M : ℕ) (xs : Axes) (f : ℕ → R) :=
  bins (range (volume xs)) (code M xs) (fun i => f (value xs i))

theorem exact_product (hv : 0 < v) (hm : 2*cardFactors v < M) (hu : u < volume (axes v))
    (f g : ℕ → R) :
    plusMul (encode M (axes v) f) (encode M (axes v) g) (code M (axes v) u) =
      dirMul f g (value (axes v) u) := by
  have h := valid_axes v
  have h' : 2*cardFactors (number (axes v)) < M := by rwa [number_eq hv]
  have hcap : ∀ i ∈ range (volume (axes v)), code M (axes v) i < M * volume (axes v) :=
    fun _ hi => code_lt h h' (mem_range.mp hi)
  unfold encode
  rw [additive_coeff _ _ hcap (code_lt h h' hu), divisor_coeff f g (value_mem hv hu),
    ← sum_divisors hv]
  apply sum_congr rfl
  intro i hi
  rw [← sum_divisors hv]
  apply sum_congr rfl
  intro j hj
  simp only [code_iff h h' (mem_range.mp hi) (mem_range.mp hj) hu]

end Mixed
end BSV2

