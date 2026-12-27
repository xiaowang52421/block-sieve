import BSV2.RAMProduct
import BSV2.Scales

/-! A deterministic scan of 0 ≤ L < D. Zero is the failure code and is
never selected. On success the result is the last passing index. -/
namespace BSV2.RAM
open Expr Trace Supply Cost
variable {T D i B n : ℕ}

def chosen (T : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if i ≠ 0 ∧ T ≤ allPrimes i then i else chosen T i

theorem chosen_le (T i : ℕ) : chosen T i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [chosen]; split <;> omega

theorem chosen_spec (T D : ℕ) :
    (chosen T D = 0 ∧ ∀ i < D, i ≠ 0 → allPrimes i < T) ∨
    (0 < chosen T D ∧ chosen T D < D ∧ T ≤ allPrimes (chosen T D)) := by
  induction D with
  | zero => exact Or.inl ⟨rfl,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ i ih =>
    rw [chosen]
    split
    next h => exact Or.inr ⟨Nat.pos_of_ne_zero h.1,Nat.lt_succ_self _,h.2⟩
    next h =>
      rcases ih with h1|h1
      · left
        refine ⟨h1.1,fun j hj hj0 => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl|rfl
        · exact h1.2 _ hl hj0
        · exact lt_of_not_ge fun hu => h ⟨hj0,hu⟩
      · exact Or.inr ⟨h1.1,Nat.lt_succ_of_lt h1.2.1,h1.2.2⟩

def testProduct : Expr := save (reg 2) (save (reg 2) primeProduct)

def selectStep : Expr := branch (reg 1) (branch (op .eq testProduct (reg 2))
  (reg 1) (reg 0)) (reg 0)

def selectL : Expr := fold (reg 1) (lit 0) selectStep

def searchCost (D : ℕ) := 4 + D*(17+D*(34+D*10))

theorem select_step (m s : Mem) (hT : 1 ≤ T) (hB : T*D ≤ B) (hi : i < D) :
    Runs m (push (push (push (push s D) T) i) (chosen T i)) B
      (14+D*(34+D*10)) (chosen T (i+1)) selectStep := by
  let v := push (push (push (push s D) T) i) (chosen T i)
  have hd := (Nat.le_mul_of_pos_left D hT).trans hB
  have ht := (Nat.le_mul_of_pos_right T (by omega : 0 < D)).trans hB
  have a : Runs m v B 1 (chosen T i) (reg 0) :=
    reg_ok _ _ (s:=v) ((chosen_le _ _).trans (hi.le.trans hd))
  have b : Runs m v B 1 i (reg 1) := reg_ok _ _ (s:=v) (hi.le.trans hd)
  have c : Runs m v B 1 T (reg 2) := reg_ok _ _ (s:=v) ht
  have d : Runs m (push v T) B 1 i (reg 2) := reg_ok _ _ (s:=push v T) (hi.le.trans hd)
  have e := save_ok c (save_ok d (prime_product_ok m v hT hi hB))
  have f := eq_ok e c (by omega)
  rw [chosen]
  by_cases hi0 : i = 0
  · rw [ite_eq_right (by simp [hi0])]
    subst i
    exact (no_ok b (branch (op .eq testProduct (reg 2)) (reg 1) (reg 0)) a).mono (by omega)
  by_cases h : T ≤ allPrimes i
  · rw [ite_eq_left ⟨hi0,h⟩]
    have g := yes_ok f (by simp [min_eq_left h]) b (reg 0)
    exact (yes_ok b hi0 g (reg 0)).mono (by omega)
  · rw [ite_eq_right (by simp [h])]
    rw [ite_eq_right (by rw [min_eq_right (le_of_not_ge h)]; exact (lt_of_not_ge h).ne)] at f
    exact (yes_ok b hi0 (no_ok f (reg 1) a) (reg 0)).mono (by omega)

theorem select_ok (m s : Mem) (hT : 1 ≤ T) (hB : T*D ≤ B) :
    Runs m (push (push s D) T) B (searchCost D) (chosen T D) selectL := by
  have hd := (Nat.le_mul_of_pos_left D hT).trans hB
  have a : Runs m (push (push s D) T) B 1 D (reg 1) := reg_ok _ _ (s:=push (push s D) T) hd
  have h := fold_ok a (lit_ok _ _ (Nat.zero_le _)) hd (chosen T) rfl
    (fun i hi => select_step m s hT hB hi)
  refine h.mono (le_of_eq ?_)
  unfold searchCost
  ring

def threshold (n : ℕ) := n.sqrt^4 + 1
def limit (n : ℕ) := 2^(ell n^3)

theorem select_smooth (h : ∃ L, Smooth n L) :
    Smooth n (chosen (threshold n) (limit n)) := by
  rcases chosen_spec (threshold n) (limit n) with h0|h1
  · obtain ⟨L,hL⟩ := h
    exact ((h0.2 L hL.2.2 hL.1.ne').not_ge hL.2.1).elim
  · exact ⟨h1.1,h1.2.2,h1.2.1⟩

theorem search_time : ∀ᶠ n in Filter.atTop, searchCost (limit n) ≤ n.sqrt := by
  filter_upwards [short_absorb 10 3] with n hn
  have hD : 2 ≤ limit n := Nat.le_self_pow (Nat.ne_of_gt (Nat.pow_pos (ell_pos n))) _
  have h1 : searchCost (limit n) ≤ 65 * (limit n)^3 := by
    have ha : limit n ≤ limit n^2 := by nlinarith
    have hb : limit n^2 ≤ limit n^3 := Nat.pow_le_pow_right (by omega) (by decide)
    unfold searchCost
    nlinarith
  refine h1.trans (le_trans ?_ hn)
  unfold limit
  rw [← pow_mul]
  have h := Nat.mul_le_mul_right (2^(ell n^3*3)) (show 65 ≤ 2^7 by decide)
  rw [← pow_add] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (by have := Nat.pow_pos (n:=3) (ell_pos n); omega))

end BSV2.RAM
