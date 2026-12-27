import BSV2.LunaReachFixedJoint

/-! Specialize the joint circuit to the reciprocal and divisor products. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2 BSV2.Poly Polynomial
variable {R : Type} [CommRing R] {u k : ℕ} {F : Polynomial R}

theorem divForm_actual (hF : F.Monic) (hp : 0 < F.natDegree) (hd : F.natDegree < u) :
    divForm F.natDegree (linearProduct u (Poly.part u (Poly.reciprocal F))) =
      Poly.quotient (u:=u) F := by
  funext x
  exact (Poly.quotient_vector hF hp hd x).symm

theorem modForm_actual (hF : F.Monic) (hp : 0 < F.natDegree) (hd : F.natDegree < u) :
    modForm F.natDegree (linearProduct u (Poly.part u (Poly.reciprocal F)))
      (linearProduct u (Poly.vector u F)) = Poly.remainder (u:=u) F := by
  funext x i
  unfold modForm
  rw [divForm_actual hF hp hd]
  exact (Poly.remainder_vector F x i).symm

theorem jointForm_actual (hF : F.Monic) (hp : 0 < F.natDegree) (hd : F.natDegree < u) :
    jointForm F.natDegree (linearProduct u (Poly.part u (Poly.reciprocal F)))
      (linearProduct u (Poly.vector u F)) =
      (fun x => Sum.elim (Poly.quotient F x) (Poly.remainder F x)) := by
  funext x i
  cases i with
  | inl i => exact congrFun (congrFun (divForm_actual hF hp hd) x) i
  | inr i => exact congrFun (congrFun (modForm_actual hF hp hd) x) i

theorem poly_joint_cost (hF : F.Monic) (hp : 0 < F.natDegree) (hd : F.natDegree < u)
    (hg : Bilinear (R:=R) (linearProduct u) k) :
    Feasible (fun x => Sum.elim (Poly.quotient (u:=u) F x) (Poly.remainder (u:=u) F x)) (2*k+k+u) :=
  (jointForm_cost F.natDegree (hg.fix_left (Poly.part u (Poly.reciprocal F)))
    (hg.fix_left (Poly.vector u F))).congr
      (fun x i => congrFun (congrFun (jointForm_actual hF hp hd) x) i)

end BSV2.Appendix.Product.Tape.Fixed

