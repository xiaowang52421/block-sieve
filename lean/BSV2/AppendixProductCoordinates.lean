import BSV2.AppendixProductLift

/-! Lane-by-lane semantics of the monic reduction and the two
directions of a multiplication in an arbitrary power basis. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}
variable {xs ys : Fin U → V b L} {zs : Fin (2*U) → V b L}
variable {C : Fin U → ZMod b}
open Monic
variable {P : Polynomial (ZMod b)}
variable {D : Fin U → ZMod b}

def lane (x : Fin U → V b L) (r : Fin L) (i : Fin U) := x i r
noncomputable def projectRow (L : ℕ) (P : Polynomial (ZMod b)) (U : ℕ) :=
  descend (spread L (reciprocal P U)) (spread L (forward P U))
noncomputable def liftRow (L : ℕ) (P : Polynomial (ZMod b)) (U : ℕ) :=
  ascend (spread L (reciprocal P U)) (spread L (forward P U))
noncomputable def extendMul (L : ℕ) (P : Polynomial (ZMod b)) (U : ℕ) (x y : Fin U → V b L) :=
  projectRow L P U (linearProduct U x y)
noncomputable def extendBack (L : ℕ) (P : Polynomial (ZMod b)) (U : ℕ) (x y : Fin U → V b L) :=
  Product.adjoint x (liftRow L P U y)

theorem lane_linear (x y : Fin U → V b L) (r : Fin L) :
    lane (linearProduct U x y) r=linearProduct U (lane x r) (lane y r) :=
  funext (fun j => lane_product x y j r)

theorem lane_mirror (x y : Fin U → V b L) (r : Fin L) :
    lane (mirrorMul x y) r=mirrorMul (lane x r) (lane y r) :=
  funext (fun j => lane_product x (Poly.reversed y) (fst j) r)

theorem lane_double (x y z : Fin U → V b L) (r : Fin L) :
    lane (double x y z) r=double (lane x r) (lane y r) (lane z r) := by
  rw [double,lane_mirror,lane_mirror]
  rfl

theorem lane_project (z : Fin (2*U) → V b L) (r : Fin L) :
    lane (projectRow L P U z) r=descend (reciprocal P U) (forward P U) (lane z r) := by
  funext i
  exact congrArg (lane z r (fst i)-·) (congrFun
    (lane_double (spread L (reciprocal P U)) (spread L (forward P U)) (high z) r) i)

theorem lane_join (x y : Fin U → V b L) (r : Fin L) :
    lane (Monic.join x y) r=Monic.join (lane x r) (lane y r) := by
  funext i
  unfold lane Monic.join
  split <;> rfl

theorem lane_lift (z : Fin U → V b L) (r : Fin L) :
    lane (liftRow L P U z) r=ascend (reciprocal P U) (forward P U) (lane z r) := by
  rw [liftRow,ascend,lane_join]
  have hn (x : Fin U → V b L) : lane (-x) r = -lane x r := rfl
  rw [hn,lane_double]
  rfl

variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable [Fact (1<b)] (W : PowerVec (ZMod b) E U)

theorem lane_projection (hu : 0<U) (z : Fin (2*U) → V b L) (r : Fin L) :
    lane (projectRow L W.relation U z) r=W.evaluate (lane z r) := by
  rw [lane_project,evaluate_eq W hu]

theorem lane_multiply (hu : 0<U) (x y : Fin U → V b L) (r : Fin L) :
    lane (extendMul L W.relation U x y) r=W.internalMul (lane x r) (lane y r) := by
  rw [extendMul,lane_project,lane_linear,scale_eq W hu]

theorem lane_back (hu : 0<U) (x y : Fin U → V b L) (r : Fin L) (z : Fin U → ZMod b) :
    pairing z (lane (extendBack L W.relation U x y) r) =
      pairing (W.internalMul (lane x r) z) (lane y r) := by
  have he : lane (extendBack L W.relation U x y) r =
      Product.adjoint (lane x r) (lane (liftRow L W.relation U y) r) :=
    funext (fun j => adjoint_lanes x _ j r)
  rw [he,lane_lift,scale_pair W hu]


end BSV2.Appendix.Product.Machine
