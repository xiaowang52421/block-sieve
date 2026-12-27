import BSV2.Layout

/-! The three-frequency product identity and the compressed low/high threshold. -/
namespace BSV2
open Finset
variable {R E : Type*} [CommRing R] [CommRing E] [Algebra R E] {n S : ℕ}

structure FourierData (R E : Type*) [CommRing R] [CommRing E] [Algebra R E] (P : Layout S) where
  F : Phase E P.N
  ξ : E
  coord : ℕ → E →ₗ[R] R
  entry : ∀ a < P.e, ∀ b < P.e, coord a (ξ^b) = if a=b then 1 else 0
  expand : ∀ z : E, (∑ a ∈ range P.e, ξ^a * algebraMap R E (coord a z)) = z

variable {P : Layout S}

/-- Below the top three active layers, include every coefficient. -/
def Layout.accept (P : Layout S) (n w a c : ℕ) :=
  w/P.r + 3 ≤ 2*H n ∨ P.readLabel a c w ≤ cutoff n S

instance (P : Layout S) (n w a c : ℕ) : Decidable (P.accept n w a c) := by
  unfold Layout.accept; infer_instance

theorem Layout.accept_three (P : Layout S) (hs : 0 < S) (n i j k : ℕ) :
    P.accept n (P.lane i + P.lane j + P.lane k) (P.a i + P.a j + P.a k)
      (P.c i + P.c j + P.c k) ↔ i+j+k ≤ cutoff n S := by
  rw [Layout.accept, P.read_three, (P.lane_three _ _ _).1]
  refine or_iff_right_of_imp fun h => ?_
  have h' := Nat.mul_le_mul_left S h
  have hi := Nat.lt_mul_div_succ i hs
  have hj := Nat.lt_mul_div_succ j hs
  have hk := Nat.lt_mul_div_succ k hs
  simp only [Nat.mul_add, Nat.mul_one] at h' hi hj hk
  unfold cutoff
  rw [Nat.mul_comm _ S]
  omega

namespace FourierData
variable (D : FourierData R E P)

def basis (a : ℕ) (x : R) := D.ξ^a * algebraMap R E x

def atom (k l : ℕ) (x : R) := D.F.χ k (P.c l) * D.basis (P.a l) x

def pick (n w c : ℕ) (z : E) :=
  ∑ a ∈ range P.e, if P.accept n w a c then D.coord a z else 0

def functional (n k w : ℕ) (z : E) :=
  ∑ c ∈ range P.N, D.pick n w c (D.F.inv * (D.F.rev k c * z))

theorem basis_pair (a b : ℕ) (x y : R) :
    D.basis a x * D.basis b y = D.basis (a+b) (x*y) := by
  unfold basis
  rw [pow_add, map_mul]
  ac_rfl

theorem atom_triple (k i j l : ℕ) (x y z : R) :
    D.atom k i x * D.atom k j y * D.atom k l z =
    D.F.χ k (P.c i+P.c j+P.c l) * D.basis (P.a i+P.a j+P.a l) (x*y*z) := by
  unfold atom
  rw [D.F.χ_add,D.F.χ_add,← D.basis_pair, ← D.basis_pair]
  ac_rfl

theorem coordinate {a b : ℕ} (ha : a < P.e) (hb : b < P.e) (x : R) :
    D.coord a (D.basis b x) = if a=b then x else 0 := by
  rw [basis, mul_comm, ← Algebra.smul_def, LinearMap.map_smul, D.entry a ha b hb,
    smul_eq_mul,mul_ite,mul_one,mul_zero]

theorem pick_atom (n w c : ℕ) {b : ℕ} (hb : b < P.e) (x : R) :
    D.pick n w c (D.basis b x) = if P.accept n w b c then x else 0 := by
  unfold pick
  rw [sum_eq_single_of_mem _ (mem_range.mpr hb)]
  · rw [D.coordinate hb hb,ite_eq_left rfl]
  · intro a ha h
    simp only [D.coordinate (mem_range.mp ha) hb, ite_eq_right h,ite_self]

@[simp] theorem pick_zero (n w c : ℕ) : D.pick n w c 0 = 0 := by simp [pick]

theorem pick_sum {ι : Type*} (s : Finset ι) (f : ι → E) (n w c : ℕ) :
    D.pick n w c (∑ i ∈ s, f i) = ∑ i ∈ s, D.pick n w c (f i) := by
  unfold pick
  rw [sum_comm (s:=s)]
  apply sum_congr rfl
  intro a _
  by_cases h : P.accept n w a c <;> simp [h]

theorem functional_sum {ι : Type*} (s : Finset ι) (f : ι → E) (n k w : ℕ) :
    D.functional n k w (∑ i ∈ s, f i) = ∑ i ∈ s, D.functional n k w (f i) := by
  unfold functional
  simp only [mul_sum,D.pick_sum]
  rw [sum_comm]

@[simp] theorem functional_zero (n k w : ℕ) : D.functional n k w 0 = 0 := by simp [functional]

theorem functional_inverse (n w : ℕ) (z : ℕ → E) :
    ∑ k ∈ range P.N, D.functional n k w (z k) =
      ∑ c ∈ range P.N, D.pick n w c (D.F.inverse z c) := by
  unfold functional
  rw [sum_comm]
  exact sum_congr rfl fun c _ => by rw [Phase.inverse,mul_sum,D.pick_sum]

theorem recover_term (n w : ℕ) {a c : ℕ} (ha : a < P.e) (hc : c < P.N) (x : R) :
    ∑ k ∈ range P.N, D.functional n k w (D.F.χ k c * D.basis a x) =
      if P.accept n w a c then x else 0 := by
  rw [D.functional_inverse n w (fun k => D.F.χ k c * D.basis a x),
    sum_eq_single_of_mem c (mem_range.mpr hc)]
  · rw [Phase.point _ _ hc hc,ite_eq_left rfl,D.pick_atom n w c ha]
  · intro b hb h
    rw [Phase.point _ _ (mem_range.mp hb) hc, ite_eq_right h,D.pick_zero]

theorem recover_three (hs : 0 < S) (n i j l : ℕ) (x y z : R) :
    ∑ k ∈ range P.N, D.functional n k (P.lane i + P.lane j + P.lane l)
      (D.atom k i x * D.atom k j y * D.atom k l z) =
    if i+j+l ≤ cutoff n S then x*y*z else 0 := by
  simp only [D.atom_triple]
  rw [D.recover_term _ _ (P.as_lt i j l) (P.cs_lt hs i j l)]
  simp only [P.accept_three hs]

end FourierData
end BSV2

