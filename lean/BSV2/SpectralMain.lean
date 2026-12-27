import BSV2.Convolution

/-! Equation (5.3), with explicit extension coordinates and the true transposed output. -/
namespace BSV2
open Finset
variable {R E : Type*} [CommRing R] [CommRing E] [Algebra R E] {n S : ℕ} {P : Layout S}

def delta (t i : ℕ) : R := if t=i then 1 else 0

def mainTrilinear (L : Labels n S) (f g z : ℕ → R) :=
  ∑ t ∈ initial n.sqrt, mainPart L f g t * z t

theorem mainTrilinear_eq (L : Labels n S) (f g z : ℕ → R) :
    mainTrilinear L f g z =
      ∑ x ∈ initial n.sqrt, ∑ y ∈ initial n.sqrt, ∑ t ∈ initial n.sqrt,
        if L.A x + L.A y + L.C t ≤ cutoff n S then f x*g y*z t else 0 := by
  unfold mainTrilinear mainPart labelSum
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem recover_delta (I : Finset ℕ) (v : ℕ → R) {t : ℕ} (ht : t ∈ I) :
    ∑ i ∈ I, v i * delta t i = v t := by
  simp only [delta,mul_ite,mul_one,mul_zero]
  exact sum_ite_eq_of_mem I t v ht

namespace FourierData
variable (D : FourierData R E P)

/-- The raw data entering the transform, including summation at shared addresses. -/
def raw (I : Finset ℕ) (A : ℕ → ℕ) (f : ℕ → R) (w c : ℕ) :=
  ∑ x ∈ I, if P.lane (A x) = w ∧ P.c (A x) = c then
    D.basis (P.a (A x)) (f x) else 0

def wave (I : Finset ℕ) (A : ℕ → ℕ) (f : ℕ → R) (k w : ℕ) :=
  D.F.forward (D.raw I A f w) k

theorem wave_eq (hs : 0 < S) (I : Finset ℕ) (A : ℕ → ℕ) (f : ℕ → R) (k : ℕ) :
    D.wave I A f k =
      collect I (fun x => P.lane (A x)) (fun x => D.atom k (A x) (f x)) := by
  funext w
  unfold wave Phase.forward raw collect
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have h : P.c (A x) ∈ range P.N := mem_range.mpr
    (by have := P.cs_lt hs (A x) (A x) (A x); omega)
  rw [sum_eq_single_of_mem _ h]
  · by_cases he : P.lane (A x) = w <;> simp [he,atom]
  · intro c _ hc
    simp [Ne.symm hc]

def product (L : Labels n S) (f g z : ℕ → R) (k : ℕ) :=
  let I := initial n.sqrt
  plusMul (plusMul (D.wave I L.A f k) (D.wave I L.A g k)) (D.wave I L.C z k)

def frequency (L : Labels n S) (f g z : ℕ → R) (k : ℕ) :=
  ∑ w ∈ range (3 * P.len n), D.functional n k w (D.product L f g z k w)

def spectral (L : Labels n S) (f g z : ℕ → R) :=
  ∑ k ∈ range P.N, D.frequency L f g z k

theorem expand_frequency (L : Labels n S) (f g z : ℕ → R) (k : ℕ) :
    D.frequency L f g z k =
      ∑ x ∈ initial n.sqrt, ∑ y ∈ initial n.sqrt, ∑ t ∈ initial n.sqrt,
        D.functional n k (P.lane (L.A x) + P.lane (L.A y) + P.lane (L.C t))
          (D.atom k (L.A x) (f x) * D.atom k (L.A y) (g y) * D.atom k (L.C t) (z t)) := by
  simp only [frequency,product,D.wave_eq L.posS]
  apply apply_triple _ _ _ _ _ _ _ _ _ (D.functional_zero n k)
  · exact fun _ _ => D.functional_sum _ _ _ _ _
  · exact fun _ hx => P.lane_lt (L.high_A hx)
  · exact fun _ hx => P.lane_lt (L.high_A hx)
  · exact fun _ ht => P.lane_lt (L.high_C ht)

/-- The computed spectral expression is the exact trilinear form for every z. -/
theorem spectral_exact (L : Labels n S) (f g z : ℕ → R) :
    D.spectral L f g z = mainTrilinear L f g z := by
  simp only [spectral,D.expand_frequency, mainTrilinear_eq]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => D.recover_three L.posS n _ _ _ _ _ _

/-- Contracting against a unit coordinate describes the value read out by transposition. -/
def spectralOutput (L : Labels n S) (f g : ℕ → R) (t : ℕ) :=
  D.spectral L f g (delta t)

theorem spectral_output_exact (L : Labels n S) (f g : ℕ → R) {t : ℕ}
    (ht : t ∈ initial n.sqrt) :
    D.spectralOutput L f g t = mainPart L f g t := by
  unfold spectralOutput
  rw [D.spectral_exact]
  exact recover_delta _ _ ht

/-- Characterization that any implementation of the transposed linear form can use. -/
theorem transpose_spec (L : Labels n S) (f g : ℕ → R) (out : ℕ → R)
    (hok : ∀ z, (∑ t ∈ initial n.sqrt, out t*z t) = D.spectral L f g z) :
    ∀ t ∈ initial n.sqrt, out t = mainPart L f g t := by
  intro t ht
  exact (recover_delta _ out ht).symm.trans
    ((hok (delta t)).trans (D.spectral_output_exact L f g ht))

def full (L : Labels n S) (M : ℕ) (regular : ℕ → Bool) (F G : ℕ → R) (q : ℕ) :=
  join n F G (D.spectralOutput L (mass n F) (mass n G))
    (Mixed.mixedFix M regular L (mass n F) (mass n G)) (n/q)

theorem full_exact (L : Labels n S) (M : ℕ) (regular : ℕ → Bool)
    (hr : ∀ v ∈ window n S, regular v → 2*ArithmeticFunction.cardFactors v < M)
    {F G f g : ℕ → R} (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g)) :
    OnTable n (D.full L M regular F G) (pref (dirMul f g)) := by
  intro q hq
  unfold full
  rw [join_eq hf hg (dual_closed hq), mass_reduction _ _ (dual_closed hq), dual_involutive hq,pref_dir]
  intro i hi
  rw [D.spectral_output_exact _ _ _ hi, Mixed.mixedFix_eq M regular L hr,
    shortRepairs_eq _ _ _ (mem_initial.mp hi).1, ← fastMain_eq,core_exact L _ _ hi]

end FourierData
end BSV2

