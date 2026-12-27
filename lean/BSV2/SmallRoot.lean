import BSV2.PowerVec
import BSV2.ShortCost

/-! Principal roots of λ-power order used in the short product, over arbitrary
nontrivial commutative base rings in which λ=2 or 3 is invertible. -/
namespace BSV2.Short
open Polynomial ShortCost
variable {R E : Type} [CommRing R] [CommRing E] {l t u k i : ℕ}

noncomputable def relation (R : Type) [CommRing R] (l t : ℕ) : R[X] :=
  if l=2 then X^t+1 else X^(2*t)+(X^t+1)

def law (l t : ℕ) (x : E) : Prop :=
  if l=2 then x^t+1=0 else x^(2*t)+(x^t+1)=0

theorem law_root (R : Type) [CommRing R] (l t : ℕ) :
    law l t (AdjoinRoot.root (relation R l t)) := by
  have h := AdjoinRoot.mk_self (f:=relation R l t)
  unfold law
  split
  next he =>
    rw [← AdjoinRoot.mk_X, ← _root_.map_pow,
      ← _root_.map_one (AdjoinRoot.mk (relation R l t)), ← _root_.map_add]
    have h' : (X:R[X])^t+1 = relation R l t := by simp [relation,he]
    rw [h']; exact h
  next he =>
    rw [← AdjoinRoot.mk_X, ← _root_.map_pow, ← _root_.map_pow,
      ← _root_.map_one (AdjoinRoot.mk (relation R l t)), ← _root_.map_add, ← _root_.map_add]
    have h' : (X:R[X])^(2*t)+(X^t+1) = relation R l t := by simp [relation,he]
    rw [h']; exact h

theorem ordinary_relation (l : ℕ) (hl : l=2 ∨ l=3) [Nontrivial R] (ht : 0 < t) :
    (relation R l t).Monic ∧ (relation R l t).natDegree = (l-1)*t := by
  have h1 : ((X:R[X])^t+1).Monic :=
    by simpa using (monic_X_pow_add_C (1:R) ht.ne')
  have h2 : ((X:R[X])^t+1).natDegree = t :=
    by simp
  rcases hl with rfl | rfl
  · simpa [relation] using And.intro h1 h2
  · have h3 : ((X:R[X])^t + 1).natDegree < ((X:R[X])^(2*t)).natDegree := by
      rw [natDegree_X_pow,h2]
      omega
    have he := (monic_X_pow (R:=R) (2*t)).add_of_left (degree_lt_degree h3)
    have hd := natDegree_add_eq_left_of_natDegree_lt h3
    simpa [relation] using And.intro he hd

theorem unit_small (hl : l=2 ∨ l=3) (z : E) (he : law l 1 z) (hu : IsUnit (l:E)) :
    z^l=1 ∧ ∀ i, 0 < i → i < l → IsUnit (z^i-1) := by
  rcases hl with rfl | rfl
  · simp only [law,ite_true,pow_one] at he
    have h : z = -1 := eq_neg_of_add_eq_zero_left he
    rw [h]
    constructor
    · ring
    · intro i hi hi'
      rw [show i=1 by omega,pow_one,show (-1:E)-1= -((2:ℕ):E) by push_cast; ring]
      exact hu.neg
  · simp only [law,show ¬ (3:ℕ)=2 by decide,ite_false,Nat.mul_one,pow_one] at he
    have h : (z-1)*(z^2-1) = (3:ℕ) := by
      push_cast
      linear_combination (z-2)*he
    constructor
    · linear_combination (z-1)*he
    · intro i hi hi'
      have hh : IsUnit ((z-1)*(z^2-1)) := by rw [h]; exact hu
      rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
      · rw [pow_one]; exact isUnit_of_mul_isUnit_left hh
      · exact isUnit_of_mul_isUnit_right hh

theorem power_mod {z : E} (h : z^l=1) (v : ℕ) : z^v = z^(v%l) := by
  conv => lhs; rw [← Nat.mod_add_div v l, pow_add,pow_mul,h,one_pow,mul_one]

theorem phase_law (hl : l=2 ∨ l=3) (x : E) (he : law l (l^k) x) (hu : IsUnit (l:E)) :
    x^(l^(k+1))=1 ∧ ∀ i, 0 < i → i < l^(k+1) → IsUnit (x^i-1) := by
  have hl' : 1 < l := by omega
  have h₁ : law l 1 (x^(l^k)) := by
    unfold law at *
    rw [pow_one,Nat.mul_one,← pow_mul,Nat.mul_comm (l^k) 2]
    exact he
  obtain ⟨ha,hb⟩ := unit_small hl _ h₁ hu
  constructor
  · rw [pow_succ,pow_mul]
    exact ha
  intro i hi hi'
  obtain ⟨e,d,hnd,hid⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi.ne' l hl'.ne'
  have hd : 0 < d := by
    by_contra! hzero
    simp [show d=0 by omega] at hid
    omega
  have he' : e ≤ k := by
    have hh := (Nat.le_mul_of_pos_right (l^e) hd).trans_lt (hid ▸ hi' : l^e*d < l^(k+1))
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hl').mp hh)
  have hm : 0 < d%l := Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr hnd)
  have hpow : i*l^(k-e) = l^k*d := by
    rw [hid, Nat.mul_right_comm, ← pow_add, Nat.add_sub_of_le he']
  apply isUnit_of_dvd_unit (sub_one_dvd_pow_sub_one (x^i) (l^(k-e)))
  rw [← pow_mul,hpow,pow_mul,power_mod ha]
  exact hb _ hm (Nat.mod_lt _ (by omega))

theorem build_phase (hl : l=2 ∨ l=3) (x : E) (he : law l (l^k) x)
    (a : E) (ha : a * (l:E) = 1) :
    ∃ F : Phase E (l^(k+1)), F.root=x ∧ F.inv=a^(k+1) := by
  have hu : IsUnit (l:E) := isUnit_iff_exists_inv.mpr ⟨a,(mul_comm ..).trans ha⟩
  obtain ⟨hr,hs⟩ := phase_law hl x he hu
  exact ⟨⟨pow_pos (by omega) _,x,a^(k+1),hr,hs,by rw [Nat.cast_pow, ← mul_pow,ha,one_pow]⟩,rfl,rfl⟩

theorem power_radix (hl : l=2 ∨ l=3) (hu : 0 < u) :
    ∃ k, radix l u = l^(k+1) ∧ radix l u/l = l^k ∧ degree l u = (l-1)*l^k := by
  have h := radixExp_pos hl hu
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have ha : radix l u = l^(k+1) := by rw [radix,hk]
  have ht : radix l u/l = l^k := by rw [ha,pow_succ,Nat.mul_div_cancel _ (by omega)]
  exact ⟨k,ha,ht,by rw [ShortCost.degree,ht]⟩

end BSV2.Short

