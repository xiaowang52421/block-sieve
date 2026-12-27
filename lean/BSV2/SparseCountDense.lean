import BSV2.SparseCountCubes

/-!
Dense work on an arbitrary union of intact cubes. A monomial layer has one
coefficient charge at each retained address. A shear layer calls the tensor
power kernel at each retained cube, separately in the e coordinates.
-/
namespace BSV2.SparseCount
open Finset Real
variable {G e ell q A : ℕ} {I : Fin G → Type} {α : ℝ}

def eligible (S : Finset (Address I)) (J : Finset (Fin G)) :=
  ∀ P : Pairs I, confined P J → stable P S

def KernelLaw (G A : ℕ) (α : ℝ) (u : ℕ → ℕ) : Prop :=
  ∀ j ≤ G, (u j:ℝ) ≤ (A:ℝ)*2^j*((j:ℝ)+1)^α

def DenseLaw (e ell q : ℕ) (α : ℝ) (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ V d : ℕ, (F V d:ℝ) ≤ (ell:ℝ)^q*e*V*((d:ℝ)+1)^α

/-- An analytic integer majorant. It need not be evaluated by the algorithm. -/
noncomputable def denseCap (e ell q : ℕ) (α : ℝ) (V d : ℕ) :=
  ⌊(ell:ℝ)^q*e*V*((d:ℝ)+1)^α⌋₊

theorem denseCap_law (e ell q : ℕ) (α : ℝ) :
    DenseLaw e ell q α (denseCap e ell q α) := fun _ _ => Nat.floor_le (by positivity)

structure Stage (I : Fin G → Type) where
  shear : Bool
  pairing : Pairs I
  coefficient : Address I → ℕ

def Stage.Local (P : Stage I) (e A : ℕ) : Prop :=
  P.shear = false → ∀ x, P.coefficient x ≤ A*e

variable [∀ i, Fintype (I i)]

theorem eligible_all (J : Finset (Fin G)) : eligible (I:=I) univ J :=
  fun P _ => stable_all P

theorem eligible_hits (w : ∀ i, I i → ℤ) (J : Finset (Fin G)) (ell : ℕ) :
    eligible (hits w J ell) Jᶜ :=
  fun _ hc => stable_hits hc w ell

variable [∀ i, DecidableEq (I i)]

noncomputable def shearWork (e : ℕ) (u : ℕ → ℕ) (P : Pairs I)
    (J : Finset (Fin G)) (S : Finset (Address I)) :=
  e * ∑ z ∈ kept (restrict P J) S, u (dim (restrict P J) z)

noncomputable def stageWork (e : ℕ) (u : ℕ → ℕ)
    (J : Finset (Fin G)) (S : Finset (Address I)) (P : Stage I) :=
  if P.shear then shearWork e u P.pairing J S else ∑ x ∈ S, P.coefficient x

noncomputable def denseReplay (e : ℕ) (u : ℕ → ℕ)
    (J : Finset (Fin G)) (S : Finset (Address I)) (ps : List (Stage I)) :=
  (ps.map (stageWork e u J S)).sum

theorem shearWork_le (e : ℕ) {u : ℕ → ℕ} (hu : KernelLaw G A α u) (ha : 0 ≤ α)
    (P : Pairs I) {J : Finset (Fin G)} {S : Finset (Address I)} (hs : eligible S J) :
    (shearWork e u P J S:ℝ) ≤ (A:ℝ)*e*S.card*((J.card:ℝ)+1)^α := by
  let Q := restrict P J
  have hc : confined Q J := restrict_confined P J
  have hj : J.card ≤ G := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hv : (∑ z ∈ kept Q S, (2:ℝ)^dim Q z) = S.card := by
    exact_mod_cast cube_volume (hs Q hc)
  rw [shearWork,Nat.cast_mul,Nat.cast_sum]
  calc
    _ ≤ (e:ℝ) * ∑ z ∈ kept Q S, (A:ℝ) * 2^dim Q z * ((J.card:ℝ)+1)^α := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
      have hle := dim_le hc z
      exact (hu _ (hle.trans hj)).trans
        (mul_le_mul_of_nonneg_left
          (rpow_le_rpow (by positivity)
            (add_le_add_left (Nat.cast_le.mpr hle) _) ha) (by positivity))
    _ = _ := by rw [← sum_mul,← mul_sum,hv]; ring

theorem stageWork_le {u : ℕ → ℕ} (hu : KernelLaw G A α u) (ha : 0 ≤ α)
    {J : Finset (Fin G)} {S : Finset (Address I)} (hs : eligible S J)
    {P : Stage I} (hp : P.Local e A) :
    (stageWork e u J S P:ℝ) ≤ (A:ℝ)*e*S.card*((J.card:ℝ)+1)^α := by
  cases h : P.shear with
  | true =>
    rw [stageWork,ite_eq_left h]
    exact shearWork_le e hu ha P.pairing hs
  | false =>
    rw [stageWork,ite_eq_right (by simp [h])]
    have hv : (∑ x ∈ S, P.coefficient x) ≤ A*e*S.card := by
      refine (sum_le_card_nsmul _ _ _ (fun x _ => hp h x)).trans_eq ?_
      rw [smul_eq_mul,mul_comm]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (one_le_rpow (by simp) ha))
    exact_mod_cast hv

theorem denseReplay_le {u : ℕ → ℕ} (hu : KernelLaw G A α u) (ha : 0 ≤ α)
    {J : Finset (Fin G)} {S : Finset (Address I)} (hs : eligible S J)
    {ps : List (Stage I)} (hp : ∀ P ∈ ps, P.Local e A) :
    (denseReplay e u J S ps:ℝ) ≤
      ((ps.length:ℝ)*A)*e*S.card*((J.card:ℝ)+1)^α := by
  rw [denseReplay,Nat.cast_list_sum,List.map_map]
  let B := (A:ℝ)*e*S.card*((J.card:ℝ)+1)^α
  calc
    _ ≤ (ps.map fun _ => B).sum :=
      List.sum_le_sum fun P hP => stageWork_le hu ha hs (hp P hP)
    _ = _ := by
      rw [List.map_const',List.sum_replicate,nsmul_eq_mul]
      unfold B
      ring

theorem denseReplay_le_cap {u : ℕ → ℕ} (hu : KernelLaw G A α u) (ha : 0 ≤ α)
    {J : Finset (Fin G)} {S : Finset (Address I)} (hs : eligible S J)
    {ps : List (Stage I)} (hp : ∀ P ∈ ps, P.Local e A)
    (hlen : ps.length*A ≤ ell^q) :
    denseReplay e u J S ps ≤ denseCap e ell q α S.card J.card := by
  refine Nat.le_floor ((denseReplay_le hu ha hs hp).trans ?_)
  have ht : (ps.length:ℝ)*A ≤ (ell:ℝ)^q := by exact_mod_cast hlen
  gcongr

end BSV2.SparseCount
