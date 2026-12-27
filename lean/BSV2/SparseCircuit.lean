import BSV2.Branch
import BSV2.SparseCount

/-! Gate theorem for a packed layer transform from explicit, local scan hypotheses.
In particular the estimates for the normal paths and for all exceptional
decodes apply to the very same operator appearing in the correctness theorem. -/
namespace BSV2.Row
open SparseCount Coding Finset
open Boundary (chunks lanes)
variable {G e β b h p ν r H ell q K L d a : ℕ} {α : ℝ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] {F : ℕ → ℕ → ℕ}

theorem chunk_le_self (r : ℕ) {B : ℕ} (hB : 0 < B) : chunks r B ≤ r :=
  (Boundary.chunk_minimal _ _ hB).mpr (Nat.le_mul_of_pos_right _ hB)

omit [∀ i, Fintype (I i)] in
theorem normal_rate (ps : List (Layer I)) (hK : 2 ≤ K) (hH : 1 ≤ H) (he : 1 ≤ e)
    (S : Finset (Address I)) (r b h ell L : ℕ) :
    chunks r (lanes b H) * e^2 * ticks ps (b0 h ps.length ell) S ≤
      pathWork ps S h H ell e L r K := by
  have h1 : e ≤ localSize H e L := by
    unfold localSize
    exact (Nat.le_mul_of_pos_left _ hH).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h2 : e^2 ≤ (localSize H e L)^K :=
    (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (he.trans h1) hK)
  rw [pathWork,Nat.mul_assoc (allVisits _ _ _),Nat.mul_comm (allVisits _ _ _)]
  exact Nat.mul_le_mul (Nat.mul_le_mul (chunk_le_self _ (Boundary.lanes_pos ..)) h2)
    (ticks_le ..)

theorem transform_gates (hp : p.Prime) (hK : 2 ≤ K) (hq : 2 ≤ q)
    (hc : Bounds G H ell e r b p q α F (evalBudget p))
    (ps : List (Step I e (ZMod (p^(ν+1))))) (hs : CanScan F ps)
    (hd : Feasible (composite ps).mulVec (F (Fintype.card (Address I)) G))
    (hl : Large H ell (plans ps).length K) (h L : ℕ) (S : Finset (Address I)) :
    Feasible (batch (chunks r (lanes b H)) (atInput (composite ps) S))
      (transform F (evalBudget p) (plans ps) S H ell h e L r b p q K) := by
  unfold transform
  dsimp only
  split
  · have h1 := (batch_pick (R:=ZMod (p^(ν+1))) (chunks r (lanes b H)) (strip e S)).seq
        (batch_cost (chunks r (lanes b H)) hd)
    apply h1.mono
    apply Nat.le_add_left_of_le
    rw [densePacked,packed,one_mul,zero_add]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))
  next hcase =>
    have hlarge : H < h^2 := Nat.lt_of_not_ge fun hh => hcase (.inl hh)
    have hroot : 2^root G ell (b0 h (plans ps).length ell) ≤ G :=
      le_of_not_gt fun hh => hcase (.inr hh)
    have hpos : 0 < b0 h (plans ps).length ell :=
      Nat.div_pos (hl.sparse hlarge).1 (by
        have := hc.large
        unfold divisor
        positivity)
    apply (all_exits hp hc.large hpos hc.logarithm hc.axes hc.power hroot hq r b ps hs S).mono
    apply Nat.le_add_left_of_le
    exact Nat.add_le_add_right (normal_rate _ hK hc.height hc.rank S _ _ _ _ _) _

theorem sweep_room (e r b H N : ℕ) :
    Fintype.card (Fin (chunks r (lanes b H)) × Fin N × Fin e) ≤
      4*sweep N e r b H := by
  simp only [Fintype.card_prod,Fintype.card_fin,sweep,packed,one_mul]
  ring_nf
  omega

theorem gate_and_reverse (hp : p.Prime) (hK : 2 ≤ K) (hq : 2 ≤ q)
    (hc : Bounds G H ell e r b p q α F (evalBudget p))
    (ps : List (Step I e (ZMod (p^(ν+1))))) (hs : CanScan F ps)
    (hd : Feasible (composite ps).mulVec (F (Fintype.card (Address I)) G))
    (hl : Large H ell (plans ps).length K) (h L : ℕ) (S : Finset (Address I)) :
    let t := chunks r (lanes b H)
    let fee := transform F (evalBudget p) (plans ps) S H ell h e L r b p q K
    ∃ P : Net (ZMod (p^(ν+1))) (Fin t × Cell I e) (Fin t × Cell I e),
      P.run = batch t (atInput (composite ps) S) ∧ P.size ≤ fee ∧ P.transpose.size ≤ 3*fee := by
  obtain ⟨P,hP,hg⟩ := transform_gates hp hK hq hc ps hs hd hl h L S
  refine ⟨P,hP,hg,?_⟩
  have hz : Fintype.card (Fin (chunks r (lanes b H)) × Cell I e) ≤
      transform F (evalBudget p) (plans ps) S H ell h e L r b p q K := by
    have h1 := sweep_room e r b H (Fintype.card (Address I))
    simp only [Fintype.card_prod,Fintype.card_fin] at h1 ⊢
    unfold transform
    exact h1.trans (Nat.le_add_right ..)
  rw [Net.transpose_size]
  omega

theorem packed_sparse_bound (hp : p.Prime) (hK : 2 ≤ K) (hq : 2 ≤ q)
    (hc : Bounds G H ell e r b p q α F (evalBudget p))
    (ps : List (Step I e (ZMod (p^(ν+1))))) (hs : CanScan F ps)
    (hd : Feasible (composite ps).mulVec (F (Fintype.card (Address I)) G))
    (hl : Large H ell (plans ps).length K) (hh : h ≤ H)
    (he : e ≤ 2^(7*ell^3)) (hL : L+1 ≤ 2^(ell^3))
    (S : Finset (Address I)) (hS : S.card*2^h ≤ Fintype.card (Address I))
    (hb : Boundary.slotBits b ≤ ell) (hD : (plans ps).length ≤ ell^d)
    (ha : exponent q d ≤ a) :
    let t := chunks r (lanes b H)
    ∃ P : Net (ZMod (p^(ν+1))) (Fin t × Cell I e) (Fin t × Cell I e),
      P.run = batch t (atInput (composite ps) S) ∧
      (P.size:ℝ)*H ≤ (((a+1)*ell^a:ℕ):ℝ)*e*r*Fintype.card (Address I)*Cost.profile H α h ∧
      (P.transpose.size:ℝ)*H ≤
        3*((((a+1)*ell^a:ℕ):ℝ)*e*r*Fintype.card (Address I)*Cost.profile H α h) := by
  obtain ⟨P,hP,hg,ht⟩ := gate_and_reverse hp hK hq hc ps hs hd hl h L S
  have h₁ := transform_le hc (valid_plans ps) hh hl he hL S hS hb hD ha
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hg)
    (Nat.cast_nonneg (α:=ℝ) H)
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr ht)
    (Nat.cast_nonneg (α:=ℝ) H)
  refine ⟨P,hP,h₂.trans h₁,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₃
  linarith only [h₃,h₁]

end BSV2.Row

