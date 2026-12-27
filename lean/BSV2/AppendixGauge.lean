import BSV2.AppendixOperator

/-!
Explicit dual charts carrying the specified coordinate to (1,v). The
auxiliary vector v is isotropic. On the orthogonal hyperplane both charts
pull back with specified coordinate zero. This will let calls along an
orthogonal subspace be shared for all choices of the specified coordinate.
-/
namespace BSV2.Appendix
open Finset
variable {l : ℕ} {I : Type} [Fintype I]

def direction (v : Vec l I) : Axis l I := (1,v)

def primary (v : Vec l I) (x : Axis l I) : Axis l I :=
  (x.1-dot v x.2,x.2+x.1 • v)

def secondary (v : Vec l I) (x : Axis l I) : Axis l I :=
  (x.1-dot v x.2,x.2+(x.1-dot v x.2) • v)

def firstInv (v : Vec l I) (x : Axis l I) : Axis l I :=
  (x.1+dot v x.2,x.2-(x.1+dot v x.2) • v)

def secondInv (v : Vec l I) (x : Axis l I) : Axis l I :=
  (x.1+dot v x.2,x.2-x.1 • v)

theorem pair_comm (x y : Axis l I) : pairing x y = pairing y x := by
  rw [pairing,pairing,dot_comm,mul_comm]

theorem pair_add (x y z : Axis l I) : pairing x (y+z) = pairing x y + pairing x z := by
  simp only [pairing,Prod.fst_add,Prod.snd_add,dot_add]
  ring

theorem pair_sub (x y z : Axis l I) : pairing x (y-z) = pairing x y - pairing x z := by
  simp only [pairing,Prod.fst_sub,Prod.snd_sub,dot_sub]
  ring

theorem pair_scale (x y : Axis l I) (a : ZMod l) :
    pairing x (a • y) = a * pairing x y := by
  simp only [pairing,Prod.smul_fst,Prod.smul_snd,dot_scale,smul_eq_mul]
  ring

theorem pair_add_left (x y z : Axis l I) : pairing (x+y) z = pairing x z + pairing y z := by
  rw [pair_comm,pair_add,pair_comm z x,pair_comm z y]

theorem pair_sub_left (x y z : Axis l I) : pairing (x-y) z = pairing x z - pairing y z := by
  rw [pair_comm,pair_sub,pair_comm z x,pair_comm z y]

theorem pair_scale_left (x y : Axis l I) (a : ZMod l) :
    pairing (a • x) y = a * pairing x y := by rw [pair_comm,pair_scale,pair_comm]

theorem pair_zero (x : Axis l I) : pairing x 0 = 0 := by simp [pairing,dot]

theorem pair_direction (v : Vec l I) (x : Axis l I) :
    pairing (direction v) x = x.1 + dot v x.2 := by simp [pairing,direction]

theorem primary_left {v : Vec l I} (hv : dot v v=0) (x : Axis l I) :
    firstInv v (primary v x) = x := by
  simp only [primary,firstInv,dot_add,dot_scale,hv,mul_zero,add_zero,sub_add_cancel,add_sub_cancel_right]

theorem primary_right {v : Vec l I} (hv : dot v v=0) (x : Axis l I) :
    primary v (firstInv v x) = x := by
  simp only [primary,firstInv,dot_sub,dot_scale,hv,mul_zero,sub_zero,add_sub_cancel_right,sub_add_cancel]

theorem secondary_left {v : Vec l I} (hv : dot v v=0) (x : Axis l I) :
    secondInv v (secondary v x) = x := by
  simp only [secondary,secondInv,dot_add,dot_scale,hv,mul_zero,add_zero,sub_add_cancel,
    add_sub_cancel_right]

theorem secondary_right {v : Vec l I} (hv : dot v v=0) (x : Axis l I) :
    secondary v (secondInv v x) = x := by
  simp only [secondary,secondInv,dot_sub,dot_scale,hv,mul_zero,sub_zero,add_sub_cancel_right,
    sub_add_cancel]

def primaryEquiv {v : Vec l I} (hv : dot v v=0) : Axis l I ≃ Axis l I :=
  ⟨primary v,firstInv v,primary_left hv,primary_right hv⟩

def secondaryEquiv {v : Vec l I} (hv : dot v v=0) : Axis l I ≃ Axis l I :=
  ⟨secondary v,secondInv v,secondary_left hv,secondary_right hv⟩

theorem gauge_dual {v : Vec l I} (hv : dot v v=0) (x y : Axis l I) :
    pairing (primary v x) (secondary v y) = pairing x y := by
  simp only [pairing,primary,secondary,dot_add_left,dot_add,dot_scale_left,dot_scale,hv]
  rw [dot_comm x.2 v]
  ring

theorem primary_axis (v x : Vec l I) (a : ZMod l) :
    primary v (a,x) = primary v (0,x) + a • direction v := by
  apply Prod.ext
  · simp [primary,direction]; ring
  · simp [primary,direction]

theorem secondary_axis (v x : Vec l I) (a : ZMod l) :
    secondary v (a,x) = secondary v (0,x) + a • direction v := by
  apply Prod.ext
  · simp [secondary,direction]; ring
  · change x + (a-dot v x) • v = x + (0-dot v x) • v + a • v
    rw [add_assoc,← add_smul,show 0-dot v x+a=a-dot v x by ring]

theorem primary_shift (v x : Vec l I) (a : ZMod l) {z : Axis l I}
    (hz : pairing (direction v) z=0) :
    primary v (a,x+z.2) = primary v (a,x)+z := by
  rw [pair_direction] at hz
  apply Prod.ext
  · simp only [primary,dot_add,Prod.fst_add]
    linear_combination -hz
  · change x+z.2 + a • v = x+a • v+z.2
    exact add_right_comm .. 

theorem secondary_shift {v : Vec l I} (hv : dot v v=0) (x : Vec l I) (a : ZMod l)
    {z : Axis l I} (hz : pairing (direction v) z=0) :
    secondary v (a,x+(z.2-z.1 • v)) = secondary v (a,x)+z := by
  rw [pair_direction] at hz
  have ht : a-dot v (x+(z.2-z.1 • v)) = a-dot v x + z.1 := by
    rw [dot_add,dot_sub,dot_scale,hv]
    linear_combination -hz
  apply Prod.ext
  · exact ht
  · simp only [secondary,Prod.snd_add,ht,add_smul]
    abel

end BSV2.Appendix
