import BSV2.AppendixRecombine

/-!
The bilinear phase kernel for one column. Its eigenvalue follows from
orthogonality after summing over the second half of the output variables.
-/
namespace BSV2.Appendix
open Matrix Finset
variable {K I : Type} [CommRing K] {l : ℕ} [Fintype I]

abbrev Twins (X : Type) := X × X
abbrev Duo (l : ℕ) (I : Type) := Twins (Vec l I)

theorem dot_add_left (x y z : Vec l I) : dot (x+y) z = dot x z + dot y z := by
  simp only [dot,Pi.add_apply,add_mul,sum_add_distrib]

theorem dot_sub_left (x y z : Vec l I) : dot (x-y) z = dot x z - dot y z := by
  simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem dot_neg_left (x y : Vec l I) : dot (-x) y = -dot x y := by
  simp only [dot,Pi.neg_apply,neg_mul,sum_neg_distrib]

theorem dot_scale_left (x y : Vec l I) (a : ZMod l) : dot (a • x) y = a * dot x y := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

def paired (F : Phase K l) (I : Type) [Fintype I] : Matrix (Duo l I) (Duo l I) K :=
  cartesian (chars F I) (chars F I)

theorem paired_apply [NeZero l] (F : Phase K l) (y x : Duo l I) :
    paired F I y x = χ F (dot y.1 x.1+dot y.2 x.2) :=
  (χ_add ..).symm

theorem fast_paired [NeZero l] [DecidableEq I] (F : Phase K l) :
    Fast F (Fintype.card (Duo l I)) (2*Fintype.card I) (paired F I) := by
  rw [Fintype.card_prod,vec_card,two_mul]
  exact (fast_chars F I).product (fast_chars F I) (vec_card l I).le (vec_card l I).le

variable [Fact l.Prime]

def chirp (F : Phase K l) (I : Type) [Fintype I] (a : ZMod l) :
    Matrix (Duo l I) (Duo l I) K :=
  Matrix.of fun y x => F.inv^Fintype.card I * χ F (a⁻¹ * dot (x.1-y.1) (y.2-x.2))

theorem complete_square (a : ZMod l) (u v s t x y : Vec l I) :
    dot u s + dot v t + a⁻¹*dot (x-s) (t-y) =
      (dot u s - a⁻¹*dot (x-s) y) + dot t (v + a⁻¹ • (x-s)) := by
  rw [dot_sub,dot_add,dot_scale,dot_comm t v,dot_comm t (x-s)]
  ring

omit [Fintype I] in
theorem unique_term {a : ZMod l} (ha : a ≠ 0) (v s x : Vec l I) :
    v + a⁻¹ • (x-s) = 0 ↔ s = x + a • v := by
  constructor
  · intro h
    have h1 := congrArg (fun z : Vec l I => a • z) h
    rw [smul_add,smul_inv_smul₀ ha,smul_zero] at h1
    exact (sub_eq_zero.mp (by rw [add_comm x,add_sub_assoc,h1])).symm
  · rintro rfl
    rw [sub_add_cancel_left,smul_neg,inv_smul_smul₀ ha,add_neg_cancel]

theorem retained_phase {a : ZMod l} (ha : a ≠ 0) (u v x y : Vec l I) :
    dot u (x+a • v) - a⁻¹*dot (x-(x+a • v)) y =
      a*dot u v+(dot u x+dot v y) := by
  rw [dot_add,dot_scale,sub_add_cancel_left,dot_neg_left,dot_scale_left,
      mul_neg,← mul_assoc,inv_mul_cancel₀ ha,one_mul]
  ring

variable [DecidableEq I]

theorem chirp_trace (F : Phase K l) {a : ZMod l} (ha : a ≠ 0) (u v s x y : Vec l I) :
    (∑ t : Vec l I, paired F I (u,v) (s,t) * chirp F I a (s,t) (x,y)) =
      if s=x+a • v then χ F (a*dot u v) * paired F I (u,v) (x,y) else 0 := by
  calc
    _ = χ F (dot u s - a⁻¹*dot (x-s) y) *
        (F.inv^Fintype.card I * ∑ t : Vec l I, χ F (dot t (v + a⁻¹ • (x-s)))) := by
      rw [mul_sum,mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [paired_apply,chirp,of_apply]
      dsimp only
      rw [mul_left_comm _ (F.inv^_),← χ_add,complete_square,χ_add]
      ring
    _ = _ := by
      rw [dot_orthogonal]
      by_cases hs : s=x+a • v
      · rw [ite_eq_left ((unique_term ha ..).mpr hs),ite_eq_left hs,hs,mul_one,
          retained_phase ha,χ_add,paired_apply]
      · rw [ite_eq_right (mt (unique_term ha ..).mp hs),ite_eq_right hs,mul_zero]

theorem chirp_eigen (F : Phase K l) {a : ZMod l} (ha : a ≠ 0) :
    Eigen (paired F I) (chirp F I a) (fun z => χ F (a * dot z.1 z.2)) := by
  unfold Eigen
  ext ⟨u,v⟩ ⟨x,y⟩
  rw [diagonal_mul,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [chirp_trace F ha]
  simp

end BSV2.Appendix
