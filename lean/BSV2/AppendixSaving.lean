import BSV2.AppendixCount

/-!
A natural-number certificate for strict savings. For parameter j choose
a = 2j+1. The extra term in a absorbs the polynomial in the bit length t
of a label letter. The factors 4 and 2 in the certificate leave enough
room for both padding and a geometric induction.
-/
namespace BSV2.Appendix
open Filter
variable {K : Type} [CommRing K] {l p ν M t j T A W σ c : ℕ}

def testPower (l p ν T j t : ℕ) :=
  (squareWeight l p ν (2*j+1) T * (t+1)^(2*(l*(2*j+1))+1))^j

theorem test_eventually (l p ν T j : ℕ) :
    ∀ᶠ t in atTop, testPower l p ν T j t ≤ 2^t := by
  let C := squareWeight l p ν (2*j+1) T
  let k := 2*(l*(2*j+1))+1
  obtain ⟨u,hu⟩ := eventually_atTop.mp (Cost.power_absorb_nat (2*C^j) (k*j))
  refine (eventually_ge_atTop u).mono fun t ht => ?_
  have h := hu (t+1) (by omega)
  rw [mul_assoc,pow_succ' 2 t] at h
  have h1 := Nat.le_of_mul_le_mul_left h (by decide)
  rw [testPower,mul_pow,← pow_mul]
  exact h1

def chooseBits (l p ν T j : ℕ) :=
  Nat.find (test_eventually l p ν T j).exists

theorem chooseBits_ok (l p ν T j : ℕ) :
    testPower l p ν T j (chooseBits l p ν T j) ≤ 2^(chooseBits l p ν T j) :=
  Nat.find_spec (test_eventually l p ν T j).exists

def chooseCopies (hp : p.Prime) (hpl : p.Coprime l) (ν a : ℕ) :=
  Nat.find (multiplicity_exists hp hpl ν a)

theorem chooseCopies_ok (hp : p.Prime) (hpl : p.Coprime l) (ν a : ℕ) :
    l*chooseCopies hp hpl ν a % p^(ν+1+a) = 1 :=
  (Nat.find_spec (multiplicity_exists hp hpl ν a)).2

def Saved (A W σ j : ℕ) := (4*σ)^(2*j) ≤ W^(2*j)*A^(j+1)

theorem Saved.scale (h : Saved A W σ j) (c : ℕ) : Saved A (W*c) (σ*c) j := by
  rw [Saved,← mul_assoc 4,mul_pow (4*σ) c,mul_pow W c,mul_right_comm (W^_)]
  exact Nat.mul_le_mul_right _ h

theorem saved_calc {u B n : ℕ}
    (h : (4*σ)^2 ≤ W^2*M*B*u^n) (hb : B^j ≤ u)
    (hM : u^(n*j+1) ≤ M) (hA : M ≤ A) :
    Saved A W σ j := by
  rw [Saved,pow_mul (4*σ)]
  calc
    _ ≤ (W^2*M*B*u^n)^j := Nat.pow_le_pow_left h _
    _ = W^(2*j)*M^j*(B^j*(u^n)^j) := by
      rw [mul_pow,mul_pow,mul_pow (W^2),pow_mul W 2 j]
      ring
    _ ≤ W^(2*j)*M^j*(u*(u^n)^j) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
    _ = W^(2*j)*M^j*u^(n*j+1) := by rw [pow_succ' u (n*j),pow_mul u]
    _ ≤ W^(2*j)*M^j*M := Nat.mul_le_mul_left _ hM
    _ = W^(2*j)*M^(j+1) := by rw [mul_assoc,pow_succ M j]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA _)

theorem groups_gain (hl : 2 ≤ l) (j t : ℕ) :
    (2^t)^(2*(l-1)*j+1) ≤ groups l (2*j+1) t := by
  have ht : 2*(l-1)*j+1 ≤ (l-1)*(2*j+1) := by
    rw [mul_add,mul_one,show (l-1)*(2*j)=2*(l-1)*j by ring]
    omega
  exact (Nat.pow_le_pow_right (by positivity) ht).trans (groups_ge (by omega) _ _)

theorem template_saves (hl : 2 ≤ l) (hu : l ≤ 3) (ht : testPower l p ν T j t ≤ 2^t) :
    Saved (blockWidth l (2*j+1) t) (blockRows l (2*j+1) t)
      (blockCalls l p ν (2*j+1) t T) j :=
  saved_calc (calls_squared hl hu (by omega : 1 ≤ 2*j+1) p ν t T) ht
    (groups_gain hl j t) (width_lower ..)

theorem rule_saves [hlp : Fact l.Prime] [hp : Fact p.Prime]
    (F : Phase K l) (B : LocalData K p ν) (hl : l=2 ∨ l=3) (hpl : p.Coprime l) (j : ℕ) :
    ∃ A W σ, 2 ≤ A ∧ 1 ≤ W ∧ Saved A W σ j ∧ Rule F A W σ := by
  let a := 2*j+1
  let T := chooseCopies hp.out hpl ν a
  let t := chooseBits l p ν T j
  obtain ⟨c,hc,h⟩ := template_rule F B hl hpl (chooseCopies_ok hp.out hpl ν a) t
  have hs := template_saves hlp.out.two_le (by omega : l ≤ 3) (chooseBits_ok l p ν T j)
  have hb : 0 < period l (groups l a t) :=
    (Nat.succ_pos _).trans_le (period_lower hlp.out.two_le _)
  have hw : 0 < blockRows l a t := streamCount_pos hlp.out.pos hb _ _ _
  exact ⟨_,_,_,width_two ..,Nat.mul_pos hw hc,hs.scale c,h⟩

end BSV2.Appendix
