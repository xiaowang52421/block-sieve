import BSV2.AppendixProductFrequency

/-! The operational answer satisfies the trilinear identity without
choosing a gate network. A separate corollary compares any LocalKernel. -/
namespace BSV2.Appendix.Product.Machine.Freq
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
variable {R : Type} [CommRing R]
variable {A D₁ : Plane Q U → V b L} {T : Plane (2*Q) U → V b L}
variable {Y₁ : Plane (2*(2*Q)) U → V b L}


variable {I : Type}
def channel (x : I → V b L) (r : Fin L) (i : I) := x i r

theorem channel_pair [Fintype I] (x y : I → V b L) (r : Fin L) :
    pairing x y r = pairing (channel x r) (channel y r) := by
  simp only [pairing,RAM.Planes.V,Finset.sum_apply,Pi.mul_apply,channel]

theorem channel_deposit [Fintype I] (x : I → V b L) (r : Fin L) (f : I → Fin n) :
    lane (deposit f x) r=deposit f (channel x r) := by
  funext i
  simp only [lane,deposit,RAM.Planes.V,Finset.sum_apply,ite_apply,Pi.zero_apply,channel]

theorem channel_cell (x y : Plane Q U → V b L) (r : Fin L) (k : Fin (2*Q)) :
    lane (Kronecker.cell x y k) r=Kronecker.cell (channel x r) (channel y r) k := by
  have h : lane (Kronecker.packed x y) r=Kronecker.packed (channel x r) (channel y r) := by
    rw [Kronecker.packed,lane_linear,channel_deposit,channel_deposit]
    rfl
  exact funext (fun i => congrFun h (Kronecker.block k i))

theorem channel_prolong (x : Plane Q U → V b L) (r : Fin L) :
    channel (PowerVec.prolong x) r=PowerVec.prolong (channel x r) := by
  funext i
  unfold channel PowerVec.prolong
  split <;> rfl

variable [Fact (1<b)] (W : PowerVec (ZMod b) E U)

theorem channel_contract (hu : 0<U) (x y : Plane Q U → V b L) (r : Fin L) :
    channel (contract W.relation x y) r =
      W.bilift (linearProduct Q) (channel x r) (channel y r) := by
  funext i
  have h := lane_projection W hu (Kronecker.cell x y i.1) r
  rw [channel_cell,W.evaluate_sum (by omega),Kronecker.cell_evaluation W] at h
  exact congrFun h i.2

def test (x y z : Plane Q U → ZMod b) (w : Plane (2*(2*Q)) U → ZMod b) :=
  pairing w (W.bilift (linearProduct (2*Q)) (W.bilift (linearProduct Q) x y)
    (W.pack (BSV2.pad (W.unpack z))))

theorem channel_test (hu : 0<U) (x y : Plane Q U → V b L)
    (w : Plane (2*(2*Q)) U → V b L) (r : Fin L) (z : Plane Q U → ZMod b) :
    pairing z (channel (result W.relation x y w) r) =
      test W (channel x r) (channel y r) z (channel w r) := by
  let u : Plane Q U → V b L := fun i _ => z i
  have h := congrFun (result_pair W.relation x y u w) r
  rw [channel_pair,channel_pair,channel_contract W hu,channel_contract W hu,channel_prolong,
    show channel u r=z from rfl] at h
  rw [test,W.pack_pad]
  exact h

theorem result_eq (hu : 0<U) (K : LocalKernel W Q) (x y : Plane Q U → V b L)
    (w : Plane (2*(2*Q)) U → V b L) :
    result W.relation x y w = K.many x y w := by
  funext i r
  have h : channel (result W.relation x y w) r =
      K.act (channel x r) (channel y r) (channel w r) := by
    apply pairing_ext
    intro z
    rw [channel_test W hu,K.act_spec]
    rfl
  rw [K.many_spec]
  exact congrFun h i

end BSV2.Appendix.Product.Machine.Freq
