import BSV2.Relabel

namespace BSV2.Cost
open Tensor Supply Short ShortCost SparseCount Filter
variable {p d n S L t s b H' a k : ℕ} {α : ℝ}

/-- A uniform height-dependent input bound for the Boolean shear kernels. -/
def Kernels (R : Type) [CommRing R] (ell t : ℕ) (α : ℝ) :=
  ∃ u : ℕ → ℕ, (∀ j, Feasible (R:=R) (shearPower j) (u j)) ∧
    ∀ j, (u j:ℝ) ≤ ((ell^t:ℕ):ℝ)*2^j*((j:ℝ)+1)^α

theorem kernel_classical (R : Type) [CommRing R] (ell : ℕ) : Kernels R ell 0 1 := by
  refine ⟨fun j => j*2^j,shear_classical,fun j => ?_⟩
  rw [pow_zero]
  exact classical_law j j le_rfl

def costExponent (t : ℕ) := 6 + (257+t)
def sparseExponent (t : ℕ) := SparseCount.exponent (costExponent t+2) 6

def bigConstant := 5*polyFactor 16000+2

theorem length_small (he : 16000 ≤ a) : 372*(1920*(a^3+1)+489) ≤ a^6 := by
  have h : 2000000 ≤ a^3 := (by decide : 2000000 ≤ 16000^3).trans (Nat.pow_le_pow_left he _)
  rw [show a^6 = a^3*a^3 by ring]
  nlinarith only [h,Nat.mul_le_mul_right (a^3) h]

theorem mono_budget (D : Design p d n L S) (hp : p.Prime) (hl : Smooth n L)
    (hC : bigConstant ≤ ell n) (t : ℕ) :
    CheapScale (PowerVec.ofData D.data) (ell n^(257+t)) := by
  have : Fact (1 < p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.one_lt⟩
  let e := D.layout.e
  have h1 : 2*e ≤ shortLength D := by
    have h := H_pos n
    have hu : e ≤ e*D.layout.r := Nat.le_mul_of_pos_right e D.layout.lanesPos
    have ht := hu.trans (Nat.le_mul_of_pos_right _ h)
    unfold shortLength
    change 2*e ≤ 64*e*D.layout.r*H n
    nlinarith only [ht,Nat.zero_le e]
  have h2 : e ≤ shortLength D := (show e ≤ 2*e by omega).trans h1
  have h3 := short_quasilinear hl h2 (radix_choice p) 16000
  have h4 := short_quasilinear hl h1 (radix_choice p) 16000
  have h5 := Nat.le_mul_of_pos_right e (Nat.pow_pos (n:=256) (ell_pos n))
  have hm := (PowerVec.ofData D.data).multiply_general D.layout.rankPos
    (short_bilinear (radix_choice p) (radix_unit d hp) (C:=16000) le_rfl _)
    (short_bilinear (radix_choice p) (radix_unit d hp) (C:=16000) le_rfl _)
  apply scale_of_bilinear
  apply hm.mono
  refine le_trans ?_ (Nat.mul_le_mul_right _ (ell_power n (show 257 ≤ 257+t by omega)))
  rw [show 257=1+256 by decide,pow_add,pow_one]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC))
  unfold bigConstant
  change work _ _ _ e + (2*work _ _ _ (2*e)+2*e) ≤ _ * e
  nlinarith only [h3,h4,h5]

theorem kernel_pair {R : Type} [CommRing R] (hc : Kernels R (ell n) t α) (G : ℕ) :
    ∃ u, HasShear R G u ∧ KernelLaw G (ell n^(257+t)) α u := by
  obtain ⟨u,h1,h2⟩ := hc
  refine ⟨u,fun j _ => h1 j,fun j _ => (h2 j).trans ?_⟩
  have he := ell_power n (show t ≤ 257+t by omega)
  gcongr

structure Ready (n b t K : ℕ) : Prop where
  modulus : 2 ≤ b
  height : 2048 ≤ H n
  capacity : 16000 ≤ ell n
  constant : bigConstant ≤ ell n
  width : Boundary.slotBits b ≤ ell n
  short : ell n ≤ H n
  fits : b ≤ H n
  Kmin : 2 ≤ K
  large : ∀ D ≤ ell n^6, SparseCount.Large (H n) (ell n) D K

theorem ready_eventually (hb : 2 ≤ b) (t : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ n in Filter.atTop, Ready n b t k := by
  filter_upwards [SparseCount.guards_eventually b b 6 k,
    ell_to_top.eventually (Filter.eventually_ge_atTop 16000),
    ell_to_top.eventually (Filter.eventually_ge_atTop bigConstant)] with n hg he hc
  obtain ⟨_,hw,hs,hb',hh,hl⟩ := hg
  exact ⟨hb,hh,he,hc,hw,hs,hb',hk,hl⟩

end BSV2.Cost

