import BSV2.RAMVanderPlan

/-! Identify both program results with the desired coefficient sums in the base ring. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine Coding.Chirp
variable {b L M u k s : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E] (B : PowerVec (ZMod b) E u) (t : E)

theorem forward_eq (ht : IsUnit t) (h : k≤s) (D : Data b L k M)
    (j : Fin s) (c : Fin u) (g : Fin M) (l : Fin L) :
    (forward B t h).act D (digit j c) g l =
      ∑ i, B.encode ((t^j.val)^(i : Fin k).val) c * D i g l := by
  erw [Plan.formula,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [matrix B t ht,sum_mul]
  simp only [forward,headCoeff,bodyCoeff,endCoeff,label,(digit_split ..).1,(digit_split ..).2]
  erw [sum_digit (m:=u) (n:=u)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun d _ => ?_
  simp only [(digit_split ..).1,(digit_split ..).2]
  ac_rfl

theorem backward_eq (ht : IsUnit t) (h : k≤s) (D : Data b L (s*u) M)
    (i : Fin k) (g : Fin M) (l : Fin L) :
    (backward B t h).act D i g l =
      ∑ j : Fin s, ∑ c : Fin u, B.encode ((t^j.val)^i.val) c * D (digit j c) g l := by
  erw [Plan.formula,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [backward,headCoeff,bodyCoeff,endCoeff,label,Fin.val_castLE]
  erw [sum_digit (m:=u) (n:=u*u)]
  refine sum_congr rfl fun c _ => ?_
  erw [matrix B t ht,sum_mul,sum_digit (m:=u) (n:=u)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun d _ => ?_
  simp only [(digit_split ..).1,(digit_split ..).2,Nat.add_comm i.val j.val]
  ac_rfl

end BSV2.RAM.Hankel
