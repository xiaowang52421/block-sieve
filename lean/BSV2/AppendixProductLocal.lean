import BSV2.AppendixProductFrequencyCost

/-! Local frequency pass. No circuit is an input to this program. The
direct specification and the comparison with any LocalKernel expose
separate interfaces to the same execution. -/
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


theorem limits (hl : Fit b L B l (8*(Q*U))) (ha : a+U≤h) (hd : d+U≤h)
    (hp : p+Q*U≤h) (ht : t+Q*U≤h) (hw : w+4*(Q*U)≤h) (hh : h+623*(Q*U)^2≤B) :
    KernelFit b L B l Q U a d p t w h := by
  have hn := hl.order
  have hq : 0<Q := Nat.pos_of_mul_pos_right (show 0<Q*U by omega)
  apply fits _ ha hd hp ht _ ((Nat.add_le_add_left (space_bound hq) h).trans hh)
  · rwa [double_span,span_eq,show 2*(2*(2*(Q*U)))=8*(Q*U) by ring]
  · rwa [show 2*(2*Q)*U=4*(Q*U) by ring]

def Specification (W : PowerVec (ZMod b) E U) (x y : Plane Q U → V b L)
    (w : Plane (2*(2*Q)) U → V b L) (z : Plane Q U → V b L) :=
  ∀ r, (∀ i, pairing i (channel z r) = test W (channel x r) (channel y r) i (channel w r)) ∧
    (channel x r=0 ∨ channel y r=0 ∨ channel w r=0 → channel z r=0)

theorem specification [Fact (1<b)] (W : PowerVec (ZMod b) E U) (hu : 0<U)
    (x y : Plane Q U → V b L) (w : Plane (2*(2*Q)) U → V b L) :
    Specification W x y w (result W.relation x y w) :=
  fun r => ⟨channel_test W hu x y w r,fun h => zero_lane W hu h⟩

theorem unique (W : PowerVec (ZMod b) E U) {x y : Plane Q U → V b L}
    (hx : Specification W A D₁ Y₁ x) (hy : Specification W A D₁ Y₁ y) : x=y := by
  funext i r
  have he : channel x r=channel y r :=
    pairing_ext (fun z => ((hx r).1 z).trans ((hy r).1 z).symm)
  exact congrFun he i

namespace KernelFit
variable [Fact (1<b)] [NeZero L] (env : KernelFit b L B l Q U a d p t w h)
include env

theorem kernel_ok (s : Mem) (ht : Tables m a d U P)
    (hx : Sheet m p A) (hy : Sheet m t D₁) (hw : Sheet m w Y₁) :
    ∃ v, Cmd.Runs m (regs s L Q U a d p t w h) B (charge b*(Q*U)*(bits (Q*U))^32) v
        (kernel b l) ∧ Keeps h (space Q U) m v ∧
      Sheet v h (result P A D₁ Y₁) := by
  obtain ⟨v,hv,hk,hr⟩ := env.run s ht hx hy hw
  obtain ⟨hq,hu,_⟩ := env.toBlocks.pos
  exact ⟨v,hv.mono (ticks_bound _ hu hq),hk,hr⟩

theorem direct (s : Mem) (ht : Tables m a d U W.relation)
    (hx : Sheet m p A) (hy : Sheet m t D₁) (hw : Sheet m w Y₁) :
    ∃ v z, Cmd.Runs m (regs s L Q U a d p t w h) B (charge b*(Q*U)*(bits (Q*U))^32) v
        (kernel b l) ∧ Keeps h (space Q U) m v ∧
      Sheet v h z ∧ Specification W A D₁ Y₁ z := by
  obtain ⟨v,hv,hk,hr⟩ := env.kernel_ok s ht hx hy hw
  exact ⟨v,_,hv,hk,hr,specification W env.toBlocks.pos.2.1 _ _ _⟩

theorem many (K : LocalKernel W Q) (s : Mem) (ht : Tables m a d U W.relation)
    (hx : Sheet m p A) (hy : Sheet m t D₁) (hw : Sheet m w Y₁) :
    ∃ v, Cmd.Runs m (regs s L Q U a d p t w h) B (charge b*(Q*U)*(bits (Q*U))^32) v
        (kernel b l) ∧ Keeps h (space Q U) m v ∧
      Sheet v h (K.many A D₁ Y₁) := by
  rw [← result_eq W env.toBlocks.pos.2.1]
  exact env.kernel_ok s ht hx hy hw

end KernelFit

end BSV2.Appendix.Product.Machine.Freq
