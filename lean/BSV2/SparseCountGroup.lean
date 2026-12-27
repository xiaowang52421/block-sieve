import BSV2.SparseCountScan

/-!
One coded group of k inputs. The point evaluations, the s scans, matrix
recovery, and three complete passes over all s expanded arrays are charged.
-/
namespace BSV2.SparseCount
open Finset Real
variable {G H ell b h D p q e s i : ℕ} {I : Fin G → Type}
  {α : ℝ} {F f : ℕ → ℕ → ℕ}

def layoutWork (N e p s : ℕ) := 3*extDegree p s * N*e*s

theorem layoutWork_le (hp : 2 ≤ p) (he : 1 ≤ ell) (hh : H < 2^ell)
    (hs : s ≤ 2*H) (q e N : ℕ) :
    layoutWork N e p s ≤ 6*ell^(q+1)*e*N*s := by
  have h1 : extDegree p s ≤ 2*ell := (extDegree_le hp hh hs).trans (by omega)
  have h2 : ell ≤ ell^(q+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right he (show 1 ≤ q+1 by omega)
  exact (Nat.mul_le_mul_right s (Nat.mul_le_mul_right e (Nat.mul_le_mul_right N
    (Nat.mul_le_mul_left 3 (h1.trans (Nat.mul_le_mul_left 2 h2)))))).trans_eq (by ring)

variable [∀ i, Fintype (I i)]

def group (F f : ℕ → ℕ → ℕ) (w : ∀ i, I i → ℤ) (ell b i e p q : ℕ) :=
  let N := Fintype.card (Address I)
  let s := G/2^i
  encodeWork f N e p s + recoverWork w ell b i e q + layoutWork N e p s +
    scanWork F w ell (2^i) p

theorem group_aux_le (hf : NodeLaw H ell q f)
    (w : ∀ i, I i → ℤ) (hw : Balanced w) (hH : 1 ≤ H) (hh : H < 2^ell)
    (he : 1 ≤ ell) (hG : G ≤ 2*H) (hp : 2 ≤ p) (hi : i ∈ validScales G ell b)
    (e : ℕ) :
    let N := Fintype.card (Address I)
    let s := G/2^i
    encodeWork f N e p s + recoverWork w ell b i e q + layoutWork N e p s ≤
      42*ell^(q+1)*e*N*s := by
  have hs : G/2^i ≤ 2*H := (Nat.div_le_self ..).trans hG
  have h1 := encodeWork_le hf hp he hh (validScale_rows hi) hs (Fintype.card (Address I)) e
  have h2 : recoverWork w ell b i e q ≤ 24*ell^(q+1)*e*Fintype.card (Address I)*(G/2^i) := by
    refine (recoverWork_le w hw hH hh.le hG hi _ _).trans ?_
    have hq : ell^q ≤ ell^(q+1) := Nat.pow_le_pow_right he (by omega)
    gcongr
  have h3 := layoutWork_le hp he hh hs q e (Fintype.card (Address I))
  exact (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans_eq (by ring)

theorem group_le (hF : DenseLaw e ell q α F) (hf : NodeLaw H ell q f)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (w : ∀ i, I i → ℤ) (hw : Balanced w)
    (hH : 1 ≤ H) (hh : H < 2^ell) (he : 1 ≤ ell) (hG : G ≤ 2*H)
    (hp : 2 ≤ p) (hi : i ∈ validScales G ell b) :
    (group F f w ell b i e p q:ℝ) ≤
      52*(ell:ℝ)^(q+1)*e*Fintype.card (Address I)*(((G/2^i:ℕ):ℝ)*((2^i:ℕ):ℝ)^α) := by
  let N := Fintype.card (Address I)
  let s := G/2^i
  have hx : ((encodeWork f N e p s + recoverWork w ell b i e q + layoutWork N e p s:ℕ):ℝ)
      ≤ 42*(ell:ℝ)^(q+1)*e*N*s := by
    exact_mod_cast group_aux_le hf w hw hH hh he hG hp hi e
  have hd : 1 ≤ (2:ℕ)^i := Nat.one_le_pow _ _ (by decide)
  have hr : (1:ℝ) ≤ ((2^i:ℕ):ℝ)^α := one_le_rpow (by exact_mod_cast hd) ha
  have h1 := hx.trans (le_mul_of_one_le_right (by positivity) hr)
  have h2 := scanWork_le hF ha ha' w hw hH hh he hG hd hp
  unfold group
  dsimp only
  rw [Nat.cast_add]
  exact (add_le_add h1 h2).trans_eq (by unfold s N; ring)

theorem group_profile (hF : DenseLaw e ell q α F) (hf : NodeLaw H ell q f)
    (ha : (1:ℝ)/2 ≤ α) (ha' : α ≤ 1) (w : ∀ i, I i → ℤ) (hw : Balanced w)
    (hH : 1 ≤ H) (hh : H < 2^ell) (he : 1 ≤ ell) (hG : G ≤ 2*H)
    (hp : 2 ≤ p) (hh' : h ≤ H) (hs : H < h^2) (hb : divisor D ell ≤ h)
    (hi : i ∈ validScales G ell (b0 h D ell)) :
    (group F f w ell (b0 h D ell) i e p q:ℝ) ≤
      52*(ell:ℝ)^(q+1)*e*Fintype.card (Address I)*
        ((ratioCost D ell:ℝ)*spread D ell*need ell (b0 h D ell) (2^i)*Cost.profile H α h) :=
  (group_le hF hf (by linarith) ha' w hw hH hh he hG hp hi).trans
    (mul_le_mul_of_nonneg_left (scale_profile ha ha' he hH hG hh' hs hb hi) (by positivity))

end BSV2.SparseCount
