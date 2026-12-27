import BSV2.AppendixCubeCoefficients

/-!
Mixed-radix digits, with coordinate zero least significant. Both the
arithmetic extractor and the reverse Horner loop are uniform, allowing
unit radices and the empty tuple.
-/
namespace BSV2.Appendix.Gen.Emit.Radix
open Finset
variable {G n r : ℕ} {a x y : Fin G → ℕ}

def number : {G : ℕ} → (Fin G → ℕ) → (Fin G → ℕ) → ℕ
  | 0, _, _ => 0
  | _+1, a, x => x 0 + a 0*number (Fin.tail a) (Fin.tail x)

def suffix : {G : ℕ} → (Fin G → ℕ) → (Fin G → ℕ) → ℕ → ℕ
  | 0, _, _, _ => 0
  | _+1, a, x, 0 => number a x
  | _+1, a, x, i+1 => suffix (Fin.tail a) (Fin.tail x) i

def weight : {G : ℕ} → (Fin G → ℕ) → Fin G → ℕ
  | 0, _, i => Fin.elim0 i
  | _+1, a, i => Fin.cases 1 (fun j => a 0*weight (Fin.tail a) j) i

theorem weight_zero (a : Fin (G+1) → ℕ) : weight a 0 = 1 := by
  rw [weight,Fin.cases_zero]

theorem weight_succ (a : Fin (G+1) → ℕ) (i : Fin G) :
    weight a i.succ = a 0*weight (Fin.tail a) i := by rw [weight,Fin.cases_succ]

def digit (a : Fin G → ℕ) (v : ℕ) (i : Fin G) := v/weight a i%a i

theorem number_lt (h : ∀ i, x i < a i) : number a x < ∏ i, a i := by
  induction G with
  | zero => simp [number]
  | succ G ih =>
    have hh := h 0
    have ht := ih (x:=Fin.tail x) (a:=Fin.tail a) (fun i => h i.succ)
    rw [number,Fin.prod_univ_succ]
    have he := Nat.mul_le_mul_left (a 0) (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at he
    exact (Nat.add_lt_add_right hh _).trans_le ((Nat.add_comm ..).le.trans he)

theorem digit_number (h : ∀ i, x i < a i) (i : Fin G) :
    digit a (number a x) i = x i := by
  induction G with
  | zero => exact Fin.elim0 i
  | succ G ih =>
    have h₀ := h 0
    have h₁ : 0 < a 0 := by omega
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [digit,weight_zero,number,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h₀]
    · rw [digit,weight_succ,number,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ h₁,
        Nat.div_eq_of_lt h₀,Nat.zero_add]
      exact ih (x:=Fin.tail x) (a:=Fin.tail a) (fun j => h j.succ) i

theorem number_inj (hx : ∀ i, x i < a i) (hy : ∀ i, y i < a i)
    (he : number a x = number a y) : x=y := by
  funext i
  rw [← digit_number hx i,he,digit_number hy i]

theorem suffix_zero (a x : Fin G → ℕ) : suffix a x 0 = number a x := by
  cases G <;> rfl

theorem suffix_end (a x : Fin G → ℕ) : suffix a x G = 0 := by
  induction G with
  | zero => rfl
  | succ G ih => exact ih _ _

theorem suffix_step (a x : Fin G → ℕ) (i : Fin G) :
    suffix a x i.val = x i + a i * suffix a x (i.val+1) := by
  induction G with
  | zero => exact Fin.elim0 i
  | succ G ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · change number a x = x 0 + a 0*suffix (Fin.tail a) (Fin.tail x) 0
      rw [number,suffix_zero]
    · exact ih (Fin.tail a) (Fin.tail x) i

theorem suffix_le (h : ∀ i, x i < a i) (r : ℕ) :
    suffix a x r ≤ number a x := by
  induction G generalizing r with
  | zero => exact le_rfl
  | succ G ih =>
    cases r with
    | zero => exact le_rfl
    | succ r =>
      have hp := Nat.zero_lt_of_lt (h 0)
      rw [suffix,number]
      exact (ih (x:=Fin.tail x) (a:=Fin.tail a) (fun i => h i.succ) r).trans
        ((Nat.le_mul_of_pos_left _ hp).trans (Nat.le_add_left ..))

end BSV2.Appendix.Gen.Emit.Radix
