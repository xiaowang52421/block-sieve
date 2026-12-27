import BSV2.SparseCountBands

/-!
Finite replay bound of Section 3. The program chooses the dense or sparse
branch using only natural-number tests. The analytic exponent α enters the
proof of the estimate, not the branching rule.
-/
namespace BSV2.SparseCount
open Finset
variable {G H ell e r b p q h D L K d : ℕ} {α : ℝ} {F f : ℕ → ℕ → ℕ}
  {I : Fin G → Type}

def Large (H ell D K : ℕ) : Prop :=
  (divisor D ell)^2 ≤ H ∧ (2*(9*K+1)*ell^3)^2 ≤ H

theorem Large.sparse (hl : Large H ell D K) (hs : H < h^2) :
    divisor D ell ≤ h ∧ 2*(9*K+1)*ell^3 ≤ h :=
  ⟨((Nat.pow_lt_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp (hl.1.trans_lt hs)).le,
   ((Nat.pow_lt_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp (hl.2.trans_lt hs)).le⟩

variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

def transform (F f : ℕ → ℕ → ℕ) (ps : List (Layer I)) (S : Finset (Address I))
    (H ell h e L r b p q K : ℕ) :=
  let N := Fintype.card (Address I)
  let beta := b0 h ps.length ell
  4*sweep N e r b H +
    if h^2 ≤ H ∨ G < 2^root G ell beta then densePacked F N G r b H
    else pathWork ps S h H ell e L r K + layersPacked F f H ell beta e r b p q ps

theorem path_rate (hc : Bounds G H ell e r b p q α F f)
    {ps : List (Layer I)} (hh : h ≤ H) (hs : H < h^2)
    (hl : Large H ell ps.length K)
    (he : e ≤ 2^(7*ell^3)) (hL : L+1 ≤ 2^(ell^3))
    (S : Finset (Address I)) (hS : S.card*2^h ≤ Fintype.card (Address I)) :
    (pathWork ps S h H ell e L r K:ℝ)*H ≤
      (rate b ell q ps.length:ℝ)*target e r (Fintype.card (Address I)) H α h := by
  let N := Fintype.card (Address I)
  have hw := pathWork_le hc.half hc.logarithm hc.axes ps (hl.sparse hs).1 S hS
    hc.rank he hL (hl.sparse hs).2 r
  have ht : (4:ℝ) ≤ rate b ell q ps.length := by
    exact_mod_cast rate_four hc.half hc.modulus q ps.length
  calc
    _ ≤ (e:ℝ)*r*N := by exact_mod_cast hw
    _ ≤ 4*target e r N H α h := unit_target hc.nonneg hc.upper hc.height hh _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (target_nonneg ..)

theorem transform_rate (hc : Bounds G H ell e r b p q α F f)
    {ps : List (Layer I)} (hw : ∀ P ∈ ps, P.Valid)
    (hh : h ≤ H) (hl : Large H ell ps.length K)
    (he : e ≤ 2^(7*ell^3)) (hL : L+1 ≤ 2^(ell^3))
    (S : Finset (Address I)) (hS : S.card*2^h ≤ Fintype.card (Address I)) :
    (transform F f ps S H ell h e L r b p q K:ℝ)*H ≤
      (totalRate b ell q ps.length:ℝ)*target e r (Fintype.card (Address I)) H α h := by
  have hp := sweep_le hc hh ps.length (Fintype.card (Address I))
  unfold transform totalRate
  dsimp only
  split
  · next htest =>
      have hcase : h^2 ≤ H ∨ (divisor ps.length ell ≤ h ∧ G ≤ 2^root G ell (b0 h ps.length ell)) := by
        by_cases hsmall : h^2 ≤ H
        · exact Or.inl hsmall
        · exact Or.inr ⟨(hl.sparse (by omega)).1,(htest.resolve_left hsmall).le⟩
      have hd := densePacked_le hc hh hcase (Fintype.card (Address I))
      have hn : 0 ≤ (6*(ell:ℝ)+8)*ps.length*((rate b ell q ps.length:ℝ)*
          target e r (Fintype.card (Address I)) H α h) :=
        mul_nonneg (by positivity) (mul_nonneg (by positivity) (target_nonneg ..))
      push_cast
      linarith only [hp,hd,hn]
  · next htest =>
      have hs : H < h^2 := Nat.lt_of_not_ge (fun hx => htest (Or.inl hx))
      have hr : 2^root G ell (b0 h ps.length ell) ≤ G :=
        Nat.le_of_not_gt (fun hx => htest (Or.inr hx))
      have hp' := path_rate hc (ps:=ps) hh hs hl he hL S hS
      have hl' := layersPacked_le hc hw hh hs (hl.sparse hs).1 hr
      push_cast
      linarith only [hp,hp',hl']

/-- Final uniform form. Its right side matches the transform field in
Cost.Fits after substituting the input height and logarithm. -/
theorem transform_le (hc : Bounds G H ell e r b p q α F f)
    {ps : List (Layer I)} (hw : ∀ P ∈ ps, P.Valid)
    (hh : h ≤ H) (hl : Large H ell ps.length K)
    (he : e ≤ 2^(7*ell^3)) (hL : L+1 ≤ 2^(ell^3))
    (S : Finset (Address I)) (hS : S.card*2^h ≤ Fintype.card (Address I))
    (hb : Boundary.slotBits b ≤ ell) (hD : ps.length ≤ ell^d)
    {k : ℕ} (hk : exponent q d ≤ k) :
    (transform F f ps S H ell h e L r b p q K:ℝ)*H ≤
      (((k+1)*ell^k:ℕ):ℝ)*e*r*Fintype.card (Address I)*Cost.profile H α h := by
  have ht : totalRate b ell q ps.length ≤ (k+1)*ell^k :=
    (totalRate_le hc.large hb hD q).trans
      ((Nat.pow_le_pow_right hc.half hk).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  refine (transform_rate hc hw hh hl he hL S hS).trans ?_
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (target_nonneg ..)).trans_eq
    (by unfold target; ring)

end BSV2.SparseCount
