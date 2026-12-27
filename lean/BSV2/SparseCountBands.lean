import BSV2.SparseCountRates

/-!
Comparison of one complete array pass, a dense replay, and one packed
scale with the same cost unit. Each case includes incomplete batches.
-/
namespace BSV2.SparseCount
open Real Finset
variable {G H ell e r b p q h D N i : ℕ} {α : ℝ} {F f : ℕ → ℕ → ℕ}
  {I : Fin G → Type}

def sweep (N e r b H : ℕ) := packed r b H 1 (N*e)

def densePacked (F : ℕ → ℕ → ℕ) (N G r b H : ℕ) := packed r b H 1 (F N G)

theorem sweep_le (hc : Bounds G H ell e r b p q α F f) (hh : h ≤ H) (D N : ℕ) :
    (sweep N e r b H:ℝ)*H ≤ (rate b ell q D:ℝ) * target e r N H α h := by
  have h1 := hc.height
  have hv := hc.room (by omega : 1 ≤ 2*H)
  have ht : 384*(Boundary.slotBits b:ℝ) ≤ rate b ell q D := by
    exact_mod_cast rate_lower hc.half b q D
  calc
    _ ≤ 96*(Boundary.slotBits b:ℝ)*r*(N*e) :=
      packed_le hc.modulus hv (by positivity) (by simp)
    _ = 96*(Boundary.slotBits b:ℝ)*((e:ℝ)*r*N) := by ring
    _ ≤ 96*(Boundary.slotBits b:ℝ)*(4*target e r N H α h) :=
      mul_le_mul_of_nonneg_left (unit_target hc.nonneg hc.upper hc.height hh e r N) (by positivity)
    _ = 384*(Boundary.slotBits b:ℝ)*target e r N H α h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (target_nonneg ..)

theorem densePacked_le (hc : Bounds G H ell e r b p q α F f) (hh : h ≤ H)
    (hd : h^2 ≤ H ∨ (divisor D ell ≤ h ∧ G ≤ 2^root G ell (b0 h D ell))) (N : ℕ) :
    (densePacked F N G r b H:ℝ)*H ≤ (rate b ell q D:ℝ) * target e r N H α h := by
  have h1 := hc.height
  have hv := hc.room (by omega : 1 ≤ 2*H)
  have hprof := dense_profile hc.nonneg hc.upper hc.half hc.height hc.axes hh hd
  have ht : 288*(Boundary.slotBits b:ℝ)*(ell:ℝ)^q*spread D ell ≤ rate b ell q D := by
    exact_mod_cast rate_dense hc.half b q D
  calc
    _ ≤ 96*(Boundary.slotBits b:ℝ)*r*((ell:ℝ)^q*e*N*((G:ℝ)+1)^α) :=
      packed_le hc.modulus hv (by positivity) (by rw [Nat.cast_one,one_mul]; exact hc.dense N G)
    _ ≤ 96*(Boundary.slotBits b:ℝ)*r*
        ((ell:ℝ)^q*e*N*(3*(spread D ell:ℝ)*Cost.profile H α h)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprof (by positivity)) (by positivity)
    _ = 288*(Boundary.slotBits b:ℝ)*(ell:ℝ)^q*spread D ell*target e r N H α h :=
      by unfold target; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (target_nonneg ..)

variable [∀ i, Fintype (I i)]

def scalePacked (F f : ℕ → ℕ → ℕ) (w : ∀ i, I i → ℤ)
    (H ell beta i e r b p q : ℕ) :=
  packed r b H (need ell beta (2^i)) (group F f w ell beta i e p q)

def signPacked (F f : ℕ → ℕ → ℕ) (w : ∀ i, I i → ℤ)
    (H ell beta e r b p q : ℕ) :=
  ∑ i ∈ validScales G ell beta, scalePacked F f w H ell beta i e r b p q

theorem scalePacked_le (hc : Bounds G H ell e r b p q α F f)
    (w : ∀ i, I i → ℤ) (hw : Balanced w) (hh : h ≤ H) (hs : H < h^2)
    (hb : divisor D ell ≤ h) (hi : i ∈ validScales G ell (b0 h D ell)) :
    (scalePacked F f w H ell (b0 h D ell) i e r b p q:ℝ)*H ≤
      (rate b ell q D:ℝ)*target e r (Fintype.card (Address I)) H α h := by
  let N := Fintype.card (Address I)
  let k := need ell (b0 h D ell) (2^i)
  let A := 52*(ell:ℝ)^(q+1)*e*N*((ratioCost D ell:ℝ)*spread D ell*Cost.profile H α h)
  have hk : k ≤ 2*H := (mem_validScales.mp hi).2.trans ((Nat.div_le_self ..).trans hc.axes)
  have hpr := profile_nonneg H h α
  have hp : 0 ≤ A := by unfold A; positivity
  have hg : (group F f w ell (b0 h D ell) i e p q:ℝ) ≤ k*A :=
    (group_profile hc.dense hc.node hc.lower hc.upper w hw hc.height hc.logarithm hc.half
      hc.axes hc.characteristic hh hs hb hi).trans_eq (by unfold A k N; ring)
  calc
    _ ≤ 96*(Boundary.slotBits b:ℝ)*r*A := packed_le hc.modulus (hc.room hk) hp hg
    _ ≤ _ := by
      rw [rate_real]
      let u := (Boundary.slotBits b:ℝ)*(ell:ℝ)^(q+1)*ratioCost D ell*spread D ell*
        target e r N H α h
      have hnon : 0 ≤ u := mul_nonneg (by positivity) (target_nonneg ..)
      have hmul := mul_le_mul_of_nonneg_right (by norm_num : (96:ℝ)*52 ≤ 5000) hnon
      unfold u target N at hmul
      unfold A N target
      convert hmul using 1 <;> ring

theorem signPacked_le (hc : Bounds G H ell e r b p q α F f)
    (w : ∀ i, I i → ℤ) (hw : Balanced w) (hh : h ≤ H) (hs : H < h^2)
    (hb : divisor D ell ≤ h) (hr : 2^root G ell (b0 h D ell) ≤ G) :
    (signPacked F f w H ell (b0 h D ell) e r b p q:ℝ)*H ≤
      (ell:ℝ)*((rate b ell q D:ℝ)*target e r (Fintype.card (Address I)) H α h) := by
  let v := validScales G ell (b0 h D ell)
  let B := (rate b ell q D:ℝ)*target e r (Fintype.card (Address I)) H α h
  have hB : 0 ≤ B := mul_nonneg (by positivity) (target_nonneg ..)
  rw [signPacked,Nat.cast_sum,sum_mul]
  calc
    _ ≤ ∑ _i ∈ v, B := sum_le_sum fun i hi => scalePacked_le hc w hw hh hs hb hi
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (validScales_card hc.logarithm hc.axes hr)) hB

/-- Three uses of the row/column primitive, with each sign treated separately.
The extra passes include clearing, projecting and accumulating arrays. -/
def layerPacked (F f : ℕ → ℕ → ℕ) (H ell beta e r b p q : ℕ) (P : Layer I) :=
  let a := 8*sweep (Fintype.card (Address I)) e r b H
  if P.shear then a + 3*(signPacked F f P.w H ell beta e r b p q +
    signPacked F f (signed P.w true) H ell beta e r b p q)
  else a

theorem layerPacked_le (hc : Bounds G H ell e r b p q α F f)
    {P : Layer I} (hw : P.Valid) (hh : h ≤ H) (hs : H < h^2)
    (hb : divisor D ell ≤ h) (hr : 2^root G ell (b0 h D ell) ≤ G) :
    (layerPacked F f H ell (b0 h D ell) e r b p q P:ℝ)*H ≤
      (6*(ell:ℝ)+8)*((rate b ell q D:ℝ)*target e r (Fintype.card (Address I)) H α h) := by
  have hpass := sweep_le hc hh D (Fintype.card (Address I))
  unfold layerPacked
  dsimp only
  split
  · next hshear =>
      have h1 := signPacked_le hc P.w (hw hshear) hh hs hb hr
      have h2 := signPacked_le hc (signed P.w true)
        (signed_balanced _ (hw hshear) true) hh hs hb hr
      push_cast
      linarith only [hpass,h1,h2]
  · have hnn : 0 ≤ (ell:ℝ)*((rate b ell q D:ℝ)*target e r (Fintype.card (Address I)) H α h) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (target_nonneg ..))
    push_cast
    linarith only [hpass,hnn]

def layersPacked (F f : ℕ → ℕ → ℕ) (H ell beta e r b p q : ℕ) (ps : List (Layer I)) :=
  (ps.map (layerPacked F f H ell beta e r b p q)).sum

theorem layersPacked_le (hc : Bounds G H ell e r b p q α F f)
    {ps : List (Layer I)} (hw : ∀ P ∈ ps, P.Valid) (hh : h ≤ H) (hs : H < h^2)
    (hb : divisor D ell ≤ h) (hr : 2^root G ell (b0 h D ell) ≤ G) :
    (layersPacked F f H ell (b0 h D ell) e r b p q ps:ℝ)*H ≤
      (ps.length:ℝ)*((6*(ell:ℝ)+8)*((rate b ell q D:ℝ)*
        target e r (Fintype.card (Address I)) H α h)) := by
  let B := (6*(ell:ℝ)+8)*((rate b ell q D:ℝ)*target e r (Fintype.card (Address I)) H α h)
  rw [layersPacked,Nat.cast_list_sum,← List.sum_map_mul_right]
  calc
    _ ≤ (ps.map fun _ => B).sum := by
      simp only [List.map_map]
      exact List.sum_le_sum fun P hp => layerPacked_le hc (hw P hp) hh hs hb hr
    _ = _ := by rw [List.map_const',List.sum_replicate,nsmul_eq_mul]

end BSV2.SparseCount
