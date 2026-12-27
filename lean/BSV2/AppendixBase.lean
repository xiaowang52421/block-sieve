import BSV2.Expand
import BSV2.Bilinear
import BSV2.SmallRoot
import BSV2.Vandermonde
import BSV2.SparseCount

/-!
Appendix A. Public fixed-radix tensor and its quantitative goal. Internally
digits are elements of ZMod l; arbitrary finite sets index the tensor axes.
-/
namespace BSV2.Appendix
open Finset
variable {K E : Type} [CommRing K] [CommRing E] {l p ν t : ℕ}

def tensor (l : ℕ) (ζ : K) (t : ℕ) (x : (Fin t → Fin l) → K) (y : Fin t → Fin l) :=
  ∑ z : Fin t → Fin l, (∏ i, ζ^((y i).val * (z i).val)) * x z

def Cheap (l : ℕ) (ζ : K) (θ : ℝ) : Prop :=
  ∃ cost : ℕ → ℕ, (∀ t, Feasible (tensor l ζ t) (cost t)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, (cost t:ℝ) ≤ C*(l:ℝ)^t*((t:ℝ)+1)^θ

/-- The residue assumptions used for local error correction. -/
structure LocalData (K : Type) [CommRing K] (p ν : ℕ) where
  residue : Type
  field : Field residue
  finite : Finite residue
  char : CharP residue p
  reduce : K →+* residue
  kernel : ∀ x, reduce x = 0 → (p:K) ∣ x
  nilpotent : (p:K)^(ν+1) = 0

attribute [instance] LocalData.field LocalData.finite LocalData.char

abbrev Vec (l : ℕ) (I : Type) := I → ZMod l
abbrev Plane (l t : ℕ) := Vec l (Fin t)

def mapPhase (π : K →+* E) (F : Phase K l) : Phase E l where
  pos := F.pos
  root := π F.root
  inv := π F.inv
  periodic := by rw [← map_pow,F.periodic,map_one]
  sep := by
    intro j hj hlt
    simpa using (F.sep j hj hlt).map π
  scale := by simpa using congrArg π F.scale

def χ (F : Phase K l) (x : ZMod l) := F.root ^ x.val

theorem χ_zero (F : Phase K l) : χ F 0 = 1 := by rw [χ,ZMod.val_zero,pow_zero]

theorem χ_mul (F : Phase K l) (x y : ZMod l) :
    χ F (x*y) = F.root ^ (x.val*y.val) := by
  rw [χ,ZMod.val_mul,← Short.power_mod F.periodic]

theorem χ_map (π : K →+* E) (F : Phase K l) (x : ZMod l) :
    χ (mapPhase π F) x = π (χ F x) := (map_pow π _ _).symm

theorem χ_period (F : Phase K l) (x : ZMod l) : χ F x ^ l = 1 := by
  rw [χ,← pow_mul,mul_comm,pow_mul,F.periodic,one_pow]

theorem χ_unit (F : Phase K l) (x : ZMod l) : IsUnit (χ F x) :=
  IsUnit.of_pow_eq_one (χ_period F x) F.pos.ne'

theorem χ_nat (F : Phase K l) (x : ℕ) : χ F (x : ZMod l) = F.root ^ x := by
  rw [χ,ZMod.val_natCast,← Short.power_mod F.periodic]

variable [NeZero l]

theorem χ_add (F : Phase K l) (x y : ZMod l) :
    χ F (x+y) = χ F x * χ F y := by
  rw [χ,χ,χ,ZMod.val_add,← Short.power_mod F.periodic,pow_add]

theorem χ_sum {J : Type} (F : Phase K l) (S : Finset J) (f : J → ZMod l) :
    χ F (∑ i ∈ S, f i) = ∏ i ∈ S, χ F (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [χ_zero]
  | @insert i S hi ih => rw [sum_insert hi,prod_insert hi,χ_add,ih]

theorem χ_cancel (F : Phase K l) (x : ZMod l) : χ F x * χ F (-x) = 1 := by
  rw [← χ_add,add_neg_cancel,χ_zero]

theorem χ_neg_cancel (F : Phase K l) (x : ZMod l) : χ F (-x) * χ F x = 1 := by
  rw [mul_comm,χ_cancel]

theorem sum_digits {R : Type} [AddCommMonoid R] (f : ZMod l → R) :
    ∑ x, f x = ∑ i ∈ range l, f (i:ZMod l) := by
  refine sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr x.val_lt)
    (fun x _ y _ h => ZMod.val_injective l h) ?_ ?_
  · intro i hi
    exact ⟨i,mem_univ _,ZMod.val_cast_of_lt (mem_range.mp hi)⟩
  · intro x _
    rw [ZMod.natCast_zmod_val]

theorem χ_orthogonal (F : Phase K l) (x : ZMod l) :
    ∑ y : ZMod l, χ F (y*x) = if x = 0 then (l:K) else 0 := by
  rw [sum_digits]
  calc
    _ = ∑ i ∈ range l, F.χ i x.val := by
      refine sum_congr rfl fun i hi => ?_
      rw [χ_mul,ZMod.val_cast_of_lt (mem_range.mp hi),Phase.χ]
    _ = _ := by simp only [F.χ_sum,Nat.mod_eq_of_lt x.val_lt,ZMod.val_eq_zero]

theorem χ_delta (F : Phase K l) (x : ZMod l) :
    F.inv * (∑ y : ZMod l, χ F (y*x)) = if x = 0 then 1 else 0 := by
  rw [χ_orthogonal]
  split <;> simp [F.scale]

omit [NeZero l] in
theorem χ_smul (F : Phase K l) (x y : ZMod l) :
    χ F (y*x) = χ F x ^ y.val := by
  rw [χ_mul,χ,← pow_mul,mul_comm]

end BSV2.Appendix
