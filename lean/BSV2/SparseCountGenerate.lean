import BSV2.SparseCountPrepare

/-! Amortized gate-table generation over every scale, sign, and program layer. -/
namespace BSV2.SparseCount
open Finset
variable {G H ell b p e q i r L beta d a : ℕ} {I : Fin G → Type}
  {α : ℝ} {F f : ℕ → ℕ → ℕ} [∀ i, Fintype (I i)]

def signSetup (F f : ℕ → ℕ → ℕ) (w : ∀ i, I i → ℤ) (ell beta e p q : ℕ) :=
  ∑ i ∈ validScales G ell beta, scaleSetup F f w ell beta i e p q

def layerSetup (F f : ℕ → ℕ → ℕ) (ell beta e p q : ℕ) (P : Layer I) :=
  Fintype.card (Address I)*G +
  if P.shear then 3*(signSetup F f P.w ell beta e p q +
    signSetup F f (signed P.w true) ell beta e p q)
  else 0

def generation (F f : ℕ → ℕ → ℕ) (ps : List (Layer I)) (H ell beta e L p q a : ℕ) :=
  let N := Fintype.card (Address I)
  (N + F N G + (ps.map (layerSetup F f ell beta e p q)).sum)*(localSize H e L)^a

def generationExponent (q d a : ℕ) := q+8+d+1+a

theorem signSetup_le (hc : Bounds G H ell e r b p q α F f) (he : ell ≤ H) (hp : p ≤ H)
    (w : ∀ i, I i → ℤ) (hw : Balanced w) (beta L : ℕ) :
    signSetup F f w ell beta e p q ≤
      186*Fintype.card (Address I)*(localSize H e L)^(q+8) := by
  have hv := (validScales_le hc.logarithm hc.axes beta).trans
    (he.trans (common_size H hc.rank L).1)
  calc
    _ ≤ ∑ _i ∈ validScales G ell beta, 186*Fintype.card (Address I)*(localSize H e L)^(q+7) :=
      sum_le_sum fun i hi => scaleSetup_le hc he hp w hw hi L
    _ ≤ localSize H e L*(186*Fintype.card (Address I)*(localSize H e L)^(q+7)) := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hv
    _ = _ := by rw [mul_comm (localSize H e L),mul_assoc,← pow_succ]

theorem layerSetup_le (hc : Bounds G H ell e r b p q α F f) (he : ell ≤ H) (hp : p ≤ H)
    {P : Layer I} (hw : P.Valid) (beta L : ℕ) :
    layerSetup F f ell beta e p q P ≤
      1118*Fintype.card (Address I)*(localSize H e L)^(q+8) := by
  let N := Fintype.card (Address I)
  let U := localSize H e L
  have hU : H ≤ U := (common_size H hc.rank L).1
  have hU' : H ≤ U^(q+8) := hU.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right (hc.height.trans hU) (by omega : 1 ≤ q+8))
  have hg : N*G ≤ 2*N*U^(q+8) := by
    exact (Nat.mul_le_mul_left N (hc.axes.trans (Nat.mul_le_mul_left 2 hU'))).trans_eq (by ring)
  unfold layerSetup
  split
  · next hshear =>
      have h1 := signSetup_le hc he hp P.w (hw hshear) beta L
      have h2 := signSetup_le hc he hp (signed P.w true)
        (signed_balanced _ (hw hshear) true) beta L
      exact (Nat.add_le_add hg (Nat.mul_le_mul_left 3 (Nat.add_le_add h1 h2))).trans_eq
        (by unfold N U; ring)
  · rw [add_zero]
    exact hg.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

theorem layersSetup_le (hc : Bounds G H ell e r b p q α F f) (he : ell ≤ H) (hp : p ≤ H)
    {ps : List (Layer I)} (hw : ∀ P ∈ ps, P.Valid) (hD : ps.length ≤ ell^d) (beta L : ℕ) :
    (ps.map (layerSetup F f ell beta e p q)).sum ≤
      1118*Fintype.card (Address I)*(localSize H e L)^(q+8+d) := by
  let U := localSize H e L
  let T := 1118*Fintype.card (Address I)*U^(q+8)
  have ht : ps.length ≤ U^d :=
    hD.trans (Nat.pow_le_pow_left (he.trans (common_size H hc.rank L).1) _)
  calc
    _ ≤ (ps.map fun _ => T).sum :=
      List.sum_le_sum fun _ h => layerSetup_le hc he hp (hw _ h) beta L
    _ ≤ U^d * T := by
      rw [List.map_const',List.sum_replicate,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ht
    _ = _ := by unfold T U; rw [pow_add _ _ d]; ring

theorem generation_le (hc : Bounds G H ell e r b p q α F f)
    (he : ell ≤ H) (hp : p ≤ H) (hH : 2048 ≤ H)
    {ps : List (Layer I)} (hw : ∀ P ∈ ps, P.Valid) (hD : ps.length ≤ ell^d)
    (beta L a : ℕ) :
    generation F f ps H ell beta e L p q a ≤
      Fintype.card (Address I)*(localSize H e L)^(generationExponent q d a) := by
  let U := localSize H e L
  let N := Fintype.card (Address I)
  let j := q+8+d
  have hu : H ≤ U := (common_size H hc.rank L).1
  have hu' : 0 < U := hc.height.trans hu
  have hc1 : 1122 ≤ U := (by decide : 1122 ≤ 2048).trans (hH.trans hu)
  have h1 : N ≤ N*U^j := Nat.le_mul_of_pos_right _ (by positivity)
  have h2 : F N G ≤ 3*N*U^j := by
    have hs : ell^q*(e*H) ≤ U^j := by
      exact (Nat.mul_le_mul (Nat.pow_le_pow_left (he.trans hu) _) (common_size H hc.rank L).2).trans
        ((pow_succ U q).symm.le.trans (Nat.pow_le_pow_right hu' (by unfold j; omega)))
    exact (dense_size hc N).trans ((by ring : 3*ell^q*e*N*H = 3*N*(ell^q*(e*H))).le.trans
      (Nat.mul_le_mul_left _ hs))
  have h3 := layersSetup_le hc he hp hw hD beta L
  calc
    _ ≤ (N*U^j + 3*N*U^j + 1118*N*U^j)*U^a :=
      Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.add_le_add h1 h2) h3)
    _ = 1122*(N*U^j*U^a) := by ring
    _ ≤ U*(N*U^j*U^a) := Nat.mul_le_mul_right _ hc1
    _ = _ := by unfold generationExponent N U j; rw [pow_add _ _ a,pow_succ]; ring

end BSV2.SparseCount
