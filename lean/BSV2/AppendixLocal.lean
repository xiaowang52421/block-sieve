import BSV2.AppendixDFT

/-!
Local correction by a fixed power. The only ring-specific inputs are
nilpotence of p and the kernel property of a finite residue field.
-/
namespace BSV2.Appendix
variable {K E : Type} [CommRing K] [CommRing E] {p l ν d : ℕ}

def powerExp (p l ν : ℕ) := p^((l-1)*ν)

theorem powerExp_pos (hp : 0 < p) (l ν : ℕ) : 0 < powerExp p l ν :=
  Nat.pow_pos hp

theorem powerExp_mod (hl : l.Prime) (hpl : p.Coprime l) (ν : ℕ) :
    powerExp p l ν ≡ 1 [MOD l] := by
  simpa only [powerExp,Nat.pow_mul,one_pow] using
    (Nat.ModEq.pow_card_sub_one_eq_one hl hpl).pow ν

theorem powerExp_fixes (hl : l.Prime) (hpl : p.Coprime l) (ν : ℕ)
    {z : K} (hz : z^l=1) : z^powerExp p l ν = z := by
  have hm : powerExp p l ν %l = 1%l := powerExp_mod hl hpl ν
  rw [Short.power_mod hz,hm,Nat.mod_eq_of_lt hl.one_lt,pow_one]

theorem radix_prime (hl : l=2 ∨ l=3) : l.Prime := by
  rcases hl with rfl | rfl <;> decide

namespace LocalData
variable (B : LocalData K p ν)
include B

theorem nontrivial : Nontrivial K := by
  have hn : (0:K) ≠ 1 := by
    intro h
    have ht := congrArg B.reduce h
    rw [map_zero,map_one] at ht
    exact zero_ne_one ht
  exact ⟨0,1,hn⟩

theorem principal_fixed (hd : ν ≤ d) {z : K} (hz : B.reduce z = 1) :
    z^(p^d) = 1 :=
  Lifting.unit_principal B.reduce B.kernel
    (pow_eq_zero_of_le (Nat.succ_le_succ hd) B.nilpotent) hz

theorem lift_equal (hd : ν ≤ d) {z y : K} (hu : IsUnit z)
    (he : B.reduce y = B.reduce z) : y^(p^d) = z^(p^d) := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  have h1 : B.reduce (y*v) = 1 := by
    rw [map_mul,he,← map_mul,hv,map_one]
  calc
    _ = (z*(y*v))^(p^d) := by rw [mul_left_comm z,hv,mul_one]
    _ = _ := by rw [mul_pow,B.principal_fixed hd h1,mul_one]

theorem unit_or_zero [Fact p.Prime] (hd : ν ≤ d) {z : K} (hu : IsUnit z)
    (hz : z^(p^d)=z) (y : K) :
    y^(p^d)=z ∨ IsUnit (y^(p^d)-z) := by
  by_cases he : B.reduce y = B.reduce z
  · exact Or.inl ((B.lift_equal hd hu he).trans hz)
  · right
    refine Lifting.survives B.reduce B.kernel B.nilpotent (Fact.out : p.Prime).pos ?_
    rw [map_sub,sub_ne_zero]
    intro h
    apply he
    apply iterateFrobenius_inj B.residue p d
    rw [iterateFrobenius_def,iterateFrobenius_def,← map_pow,← map_pow,hz]
    exact h

theorem repaired [Fact p.Prime] (hl : l.Prime) (hpl : p.Coprime l) {z : K}
    (hz : z^l=1) (y : K) : y^powerExp p l ν = z ∨ IsUnit (y^powerExp p l ν-z) :=
  B.unit_or_zero (Nat.le_mul_of_pos_left ν (by have := hl.two_le; omega : 0 < l-1))
    (IsUnit.of_pow_eq_one hz hl.ne_zero) (powerExp_fixes hl hpl ν hz) y

theorem repaired_map [Fact p.Prime] (π : K →+* E) (hl : l.Prime) (hpl : p.Coprime l)
    {z : K} (hz : z^l=1) (y : K) :
    (π y)^powerExp p l ν = π z ∨ IsUnit ((π y)^powerExp p l ν - π z) := by
  rw [← map_pow,← map_sub]
  exact (B.repaired hl hpl hz y).imp (congrArg π) (fun hu => hu.map π)

end LocalData

end BSV2.Appendix
