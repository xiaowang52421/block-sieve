import BSV2.SparseCountPaths

/-!
Absorbing the normal paths. A proposal may pay a fixed polynomial in
H e (L+1) separately for every independent input. Both the code count and
the absorption use integer powers only.
-/
namespace BSV2.SparseCount
open Finset
variable {N G b H ell h D e L r K : ℕ} {I : Fin G → Type}

def divisor (D ell : ℕ) := 64*(D+1)*ell
def b0 (h D ell : ℕ) := h / divisor D ell

theorem divisor_pos (D : ℕ) (he : 1 ≤ ell) : 0 < divisor D ell := by
  unfold divisor
  positivity

theorem b0_pos (he : 1 ≤ ell) (hh : divisor D ell ≤ h) : 0 < b0 h D ell :=
  Nat.div_pos hh (divisor_pos _ he)

theorem b0_upper (h D ell : ℕ) : divisor D ell * b0 h D ell ≤ h :=
  Nat.mul_div_le _ _

theorem b0_lower (he : 1 ≤ ell) (hh : divisor D ell ≤ h) :
    h+1 ≤ 2*divisor D ell*b0 h D ell := by
  have hi : h < b0 h D ell * divisor D ell + divisor D ell :=
    Nat.lt_div_mul_add (divisor_pos _ he)
  have h1 := Nat.le_mul_of_pos_left (divisor D ell) (b0_pos he hh)
  rw [mul_assoc,mul_comm (divisor D ell)]
  omega

theorem exponent_le (he : 1 ≤ ell) (hb : 1 ≤ b) (hh : divisor D ell*b ≤ h) :
    D+1 + (ell+1)*(D*(b+1)) ≤ h/3 := by
  have h1 : D+1 ≤ (D+1)*ell*b :=
    (Nat.le_mul_of_pos_right _ he).trans (Nat.le_mul_of_pos_right _ hb)
  have h2 : (ell+1)*(D*(b+1)) ≤ 4*((D+1)*ell*b) := by
    calc
      _ ≤ (2*ell)*((D+1)*(2*b)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
  have h3 : 64*((D+1)*ell*b) ≤ h := by
    rw [divisor] at hh
    simpa only [mul_assoc] using hh
  omega

theorem budget_le (he : 1 ≤ ell) (hH : H < 2^ell) (hG : G ≤ 2*H)
    (hh : divisor D ell ≤ h) :
    budget G (b0 h D ell) D ≤ 2^(h/3) := by
  have h1 : D+1 ≤ 2^(D+1) := Nat.lt_two_pow_self.le
  have h2 : G+1 ≤ 2^(ell+1) := by rw [pow_succ]; omega
  have h3 := exponent_le he (b0_pos he hh) (b0_upper h D ell)
  calc
    _ ≤ 2^(D+1)*(2^(ell+1))^(D*(b0 h D ell+1)) := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 _)
    _ = 2^(D+1+(ell+1)*(D*(b0 h D ell+1))) := by rw [← pow_mul,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h3

theorem paths_fraction [∀ i, DecidableEq (I i)]
    (he : 1 ≤ ell) (hH : H < 2^ell) (hG : G ≤ 2*H)
    (ps : List (Layer I)) (hh : divisor ps.length ell ≤ h)
    (S : Finset (Address I)) (hS : S.card*2^h ≤ N) :
    allVisits (b0 h ps.length ell) ps S * 2^(h-h/3) ≤ N := by
  calc
    _ ≤ S.card * 2^(h/3) * 2^(h-h/3) :=
      Nat.mul_le_mul_right _
        ((allVisits_le ..).trans (Nat.mul_le_mul_left _ (budget_le he hH hG hh)))
    _ = S.card * 2^h := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : h/3 ≤ h)]
    _ ≤ _ := hS

def localSize (H e L : ℕ) := H * e * (L+1)

theorem localSize_le (hH : H < 2^ell) (he : e ≤ 2^(7*ell^3)) (hL : L+1 ≤ 2^(ell^3)) :
    localSize H e L ≤ 2^(9*ell^3) := by
  have hc : ell ≤ ell^3 := by
    by_cases h : ell = 0
    · simp [h]
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide : 1 ≤ 3)
  calc
    _ ≤ 2^(ell^3)*2^(7*ell^3)*2^(ell^3) :=
      Nat.mul_le_mul (Nat.mul_le_mul (hH.le.trans (Nat.pow_le_pow_right (by decide) hc)) he) hL
    _ = _ := by rw [← pow_add,← pow_add]; congr 1; omega

theorem localAbsorb (hH : H < 2^ell) (he : e ≤ 2^(7*ell^3)) (hL : L+1 ≤ 2^(ell^3))
    (hk : 2*(9*K+1)*ell^3 ≤ h) :
    (localSize H e L)^K * H ≤ 2^(h-h/3) := by
  have hc : ell ≤ ell^3 := by
    by_cases h : ell = 0
    · simp [h]
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide : 1 ≤ 3)
  have h1 : 2*(9*ell^3*K+ell^3) ≤ h := by
    exact (by ring : 2*(9*ell^3*K+ell^3) = 2*(9*K+1)*ell^3).le.trans hk
  calc
    _ ≤ (2^(9*ell^3))^K * 2^ell :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (localSize_le hH he hL) _) hH.le
    _ = 2^(9*ell^3*K+ell) := by rw [← pow_mul,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

def pathWork [∀ i, DecidableEq (I i)] (ps : List (Layer I)) (S : Finset (Address I))
    (h H ell e L r K : ℕ) :=
  allVisits (b0 h ps.length ell) ps S * r * (localSize H e L)^K

theorem pathWork_le [∀ i, DecidableEq (I i)]
    (he : 1 ≤ ell) (hH : H < 2^ell) (hG : G ≤ 2*H)
    (ps : List (Layer I)) (hh : divisor ps.length ell ≤ h)
    (S : Finset (Address I)) (hS : S.card*2^h ≤ N)
    (he0 : 1 ≤ e) (he' : e ≤ 2^(7*ell^3)) (hL : L+1 ≤ 2^(ell^3))
    (hk : 2*(9*K+1)*ell^3 ≤ h) (r : ℕ) :
    pathWork ps S h H ell e L r K * H ≤ e*r*N := by
  rw [pathWork,mul_assoc _ _ H]
  calc
    _ ≤ allVisits (b0 h ps.length ell) ps S * r * 2^(h-h/3) :=
      Nat.mul_le_mul_left _ (localAbsorb hH he' hL hk)
    _ = r * (allVisits (b0 h ps.length ell) ps S * 2^(h-h/3)) := by ring
    _ ≤ r*N := Nat.mul_le_mul_left _ (paths_fraction he hH hG ps hh S hS)
    _ ≤ _ := by rw [mul_assoc e]; exact Nat.le_mul_of_pos_left _ he0

end BSV2.SparseCount
