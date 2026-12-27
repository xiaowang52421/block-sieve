import BSV2.AppendixProductExtensionRun
import BSV2.Expand

/-! Quasilinear bound with one coefficient for both directions, and
the base matrix giving the scalar action in each lane. -/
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
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {W : PowerVec (ZMod b) E U}

def extCoeff (b : ℕ) := 1000+mixCost b+(2^33+3)*coefficient b

theorem ext_bound (b : ℕ) (hu : 0<U) :
    extTime b U ≤ extCoeff b*U*(bits U)^32 := by
  have h := Nat.le_mul_of_pos_right U (Nat.pow_pos (n:=32) (bits_pos U))
  have hm := Nat.mul_le_mul_left (mixCost b) h
  unfold extTime extBase extCoeff reduceTime pairTime mirrorTime
  nlinarith only [hu,h,hm,adjoint_bound b hu]

def scalar (W : PowerVec (ZMod b) E U) (c : E) : Matrix (Fin U) (Fin U) (ZMod b) :=
  Matrix.of (W.rho c)

def act (W : PowerVec (ZMod b) E U) (rev : Bool) (c : E) :=
  if rev then (scalar W c).transpose else scalar W c

theorem scalar_apply (W : PowerVec (ZMod b) E U) (x y : Fin U → ZMod b) :
    (scalar W (W.decode x)).mulVec y=W.internalMul x y :=
  funext (W.rho_apply (W.decode x) y)

theorem act_lanes [Fact (1<b)] (W : PowerVec (ZMod b) E U) (hu : 0<U) (rev : Bool)
    (x y : Fin U → V b L) (r : Fin L) :
    lane (extensionResult W.relation rev x y) r =
      (act W rev (W.decode (lane x r))).mulVec (lane y r) := by
  cases rev
  · exact (lane_multiply W hu x y r).trans (scalar_apply W _ _).symm
  · apply pairing_ext
    intro z
    let A := scalar W (W.decode (lane x r))
    change pairing z (lane (extendBack L W.relation U x y) r) =
      pairing z (A.transpose.mulVec (lane y r))
    rw [lane_back W hu,← scalar_apply W,pairing_swap z,pairing_swap _ (lane y r),
      Matrix.mulVec_transpose]
    exact Matrix.dotProduct_mulVec _ A _

theorem Cell.scale_ok [Fact (1<b)] [NeZero L] (env : Cell b L B l U a d p t h)
    (s : Mem) (rev : Bool) (ht : Tables m a d U W.relation)
    (hx : Vector m p xs) (hy : Vector m t ys) :
    ∃ v, Cmd.Runs m (extRegs s L U a d p t h rev) B
          (extCoeff b*U*(bits U)^32) v (extension b l) ∧
      Keeps h (extSize U) m v ∧ Vector v h (fun i r =>
        (act W rev (W.decode (lane xs r))).mulVec (lane ys r) i) := by
  obtain ⟨v,hv,hk,hr⟩ := env.extension_ok s rev ht hx hy
  refine ⟨v,hv.mono (ext_bound _ env.order),hk,?_⟩
  have he : extensionResult W.relation rev xs ys = (fun i r =>
      (act W rev (W.decode (lane xs r))).mulVec (lane ys r) i) :=
    funext (fun i => funext (fun r => congrFun (act_lanes W env.order rev xs ys r) i))
  rwa [← he]


end BSV2.Appendix.Product.Machine
