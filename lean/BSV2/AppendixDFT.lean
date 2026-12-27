import BSV2.AppendixBase

/-!
The tensor Fourier transform on a grid and its inverse over a commutative
ring. Orthogonality uses the principal-root assumptions of Phase.
-/
namespace BSV2.Appendix
open Finset
variable {K E I : Type} [CommRing K] [CommRing E] {l t : ℕ} [NeZero l]

def digitEquiv (l : ℕ) [NeZero l] : Fin l ≃ ZMod l where
  toFun := fun i => (i.val:ZMod l)
  invFun := fun x => ⟨x.val,x.val_lt⟩
  left_inv := fun i => Fin.ext (ZMod.val_cast_of_lt i.isLt)
  right_inv := fun x => ZMod.natCast_zmod_val x

def vecEquiv (l t : ℕ) [NeZero l] : (Fin t → Fin l) ≃ Plane l t :=
  Equiv.piCongrRight fun _ => digitEquiv l

theorem vecEquiv_val (y : Fin t → Fin l) (i : Fin t) :
    (vecEquiv l t y i).val = (y i).val := ZMod.val_cast_of_lt (y i).isLt

variable [Fintype I]

def dot (x y : Vec l I) := ∑ i, x i * y i

omit [NeZero l] in
theorem dot_comm (x y : Vec l I) : dot x y = dot y x :=
  sum_congr rfl fun _ _ => mul_comm .. 

omit [NeZero l] in
theorem dot_add (x y z : Vec l I) : dot x (y+z) = dot x y + dot x z := by
  simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]

omit [NeZero l] in
theorem dot_sub (x y z : Vec l I) : dot x (y-z) = dot x y - dot x z := by
  simp only [dot,Pi.sub_apply,mul_sub,sum_sub_distrib]

omit [NeZero l] in
theorem dot_neg (x y : Vec l I) : dot x (-y) = -dot x y := by
  simp only [dot,Pi.neg_apply,mul_neg,sum_neg_distrib]

omit [NeZero l] in
theorem dot_scale (x y : Vec l I) (a : ZMod l) : dot x (a • y) = a * dot x y := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm]

variable [DecidableEq I]

theorem vec_card (l : ℕ) [NeZero l] (I : Type) [Fintype I] [DecidableEq I] :
    Fintype.card (Vec l I) = l^Fintype.card I := by rw [Fintype.card_fun,ZMod.card]

theorem plane_card (l : ℕ) [NeZero l] (t : ℕ) :
    Fintype.card (Plane l t) = l^t := by rw [vec_card,Fintype.card_fin]

def dft (F : Phase K l) (x : Vec l I → K) (y : Vec l I) :=
  ∑ z, χ F (dot y z) * x z

def idft (F : Phase K l) (x : Vec l I → K) (y : Vec l I) :=
  F.inv^Fintype.card I * dft F x (-y)

theorem dot_orthogonal (F : Phase K l) (x : Vec l I) :
    F.inv^Fintype.card I * (∑ y : Vec l I, χ F (dot y x)) = if x = 0 then 1 else 0 := by
  calc
    _ = ∏ i, (F.inv * ∑ y : ZMod l, χ F (y*x i)) := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.prod_sum]
      simp only [dot,χ_sum]
    _ = _ := by
      simp only [χ_delta,prod_ite_zero,prod_const_one,mem_univ,forall_const]
      simp only [funext_iff,Pi.zero_apply]

theorem dft_twice (F : Phase K l) (x : Vec l I → K) (z : Vec l I) :
    F.inv^Fintype.card I * dft F (dft F x) z = x (-z) := by
  unfold dft
  simp only [mul_sum]
  rw [sum_comm]
  refine Eq.trans (b:=∑ y : Vec l I, if y = -z then x y else 0) ?_
    (Fintype.sum_ite_eq' _ _)
  refine sum_congr rfl fun y _ => ?_
  calc
    _ = F.inv^Fintype.card I * (∑ t, χ F (dot t (z+y))) * x y := by
      rw [mul_sum,sum_mul]
      refine sum_congr rfl fun t _ => ?_
      rw [dot_comm z t,dot_add,χ_add]
      ring
    _ = _ := by
      rw [dot_orthogonal]
      by_cases h : y = -z
      · simp [h]
      · have hn : z+y ≠ 0 := fun he => h (eq_neg_of_add_eq_zero_right he)
        simp [hn,h]

theorem idft_dft (F : Phase K l) (x : Vec l I → K) : idft F (dft F x) = x := by
  funext y
  rw [idft,dft_twice,neg_neg]

theorem dft_scale (F : Phase K l) (x : Vec l I → K) (a : K) (z : Vec l I) :
    dft F (fun i => a*x i) z = a*dft F x z := by
  rw [dft,dft,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm .. 

theorem dft_reflect (F : Phase K l) (x : Vec l I → K) (z : Vec l I) :
    dft F (fun i => x (-i)) z = dft F x (-z) := by
  rw [dft,dft,← Equiv.sum_comp (Equiv.neg (Vec l I)) (fun i => χ F (dot (-z) i)*x i)]
  exact sum_congr rfl fun i _ => by
    rw [Equiv.neg_apply,dot_neg,dot_comm (-z),dot_neg,neg_neg,dot_comm i z]

theorem dft_idft (F : Phase K l) (x : Vec l I → K) : dft F (idft F x) = x := by
  funext y
  unfold idft
  rw [dft_scale,dft_reflect,dft_twice,neg_neg]

theorem dft_inj (F : Phase K l) : Function.Injective (dft (I:=I) F) :=
  Function.LeftInverse.injective (idft_dft F)

theorem tensor_eq (F : Phase K l) (x : (Fin t → Fin l) → K) (y : Fin t → Fin l) :
    dft F (x ∘ (vecEquiv l t).symm) (vecEquiv l t y) = tensor l F.root t x y := by
  rw [dft,tensor,← (vecEquiv l t).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  simp only [dot,χ_sum,χ_mul,vecEquiv_val,Function.comp_apply,Equiv.symm_apply_apply]

end BSV2.Appendix
