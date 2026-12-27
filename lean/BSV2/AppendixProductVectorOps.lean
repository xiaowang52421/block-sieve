import BSV2.AppendixProductDouble

/-! Linear-time SIMD copy, negation and difference on finite
vectors. All three permit a source to follow the destination. -/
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

def copyCode := stream 2 0 (indexE 2 (reg 0))
def negativeCode (b : ℕ) := stream 3 1 (subE b 1 (zeroE 1) (indexE 3 (reg 0)))
def diffCode (b : ℕ) := stream 4 1 (subE b 1 (indexE 3 (reg 0)) (indexE 4 (reg 0)))

theorem copy_ok (s : Mem) (hs : Space b L B) (ha : a+U≤B) (hh : h+U≤B)
    (hp : Apart a U h U) (hx : Vector m a xs) :
    ∃ v, Cmd.Runs m (frame s [U,a,h]) B (3+U*11) v copyCode ∧
      Keeps h U m v ∧ Vector v h xs := by
  let g := frame s [U,a,h]
  refine vector_ok (s:=g) (d:=2) (n:=0) (t:=4) hh rfl rfl ?_
  intro i v hv
  have hi := i.isLt
  let f := push g i.val
  have h₀ := slot_ok v 0 (s:=f) (x:=i.val) rfl (show i.val≤B by omega)
  have h₂ := slot_ok v 2 (s:=f) (x:=a) rfl (show a≤B by omega)
  exact (hx.transfer hv hp).access hs ha h₂ i h₀

theorem negative_ok [NeZero b] (s : Mem) (hs : Space b L B) (ha : a+U≤B) (hh : h+U≤B)
    (hp : Apart a U h U) (hx : Vector m a xs) :
    ∃ v, Cmd.Runs m (frame s [L,U,a,h]) B (3+U*(21+mixCost b)) v (negativeCode b) ∧
      Keeps h U m v ∧ Vector v h (-xs) := by
  let g := frame s [L,U,a,h]
  rw [show 21+mixCost b=14+mixCost b+7 by omega]
  refine vector_ok (s:=g) (d:=3) (n:=1) (t:=14+mixCost b) hh rfl rfl ?_
  intro i v hv
  have hi := i.isLt
  let f := push g i.val
  have h₀ := slot_ok v 0 (s:=f) (x:=i.val) rfl (show i.val≤B by omega)
  have h₃ := slot_ok v 3 (s:=f) (x:=a) rfl (show a≤B by omega)
  have hl := (hx.transfer hv hp).access hs ha h₃ i h₀
  have ht := subE_ok hs (s:=f) (k:=1) rfl (zeroE_ok hs (k:=1) (s:=f) rfl v) hl
  rw [zero_sub] at ht
  exact ht

theorem diff_ok [NeZero b] (s : Mem) (hs : Space b L B)
    (ha : a+U≤B) (hd : d+U≤B) (hh : h+U≤B)
    (hp : Apart a U h U) (hq : Apart d U h U)
    (hx : Vector m a xs) (hy : Vector m d ys) :
    ∃ v, Cmd.Runs m (opRegs s L U a d h) B (3+U*(15+mixCost b)) v (diffCode b) ∧
      Keeps h U m v ∧ Vector v h (xs-ys) := by
  let g := opRegs s L U a d h
  rw [show 15+mixCost b=8+mixCost b+7 by omega]
  refine vector_ok (s:=g) (d:=4) (n:=1) (t:=8+mixCost b) hh rfl rfl ?_
  intro i v hv
  have hi := i.isLt
  let f := push g i.val
  have h₀ := slot_ok v 0 (s:=f) (x:=i.val) rfl (show i.val≤B by omega)
  have h₃ := slot_ok v 3 (s:=f) (x:=a) rfl (show a≤B by omega)
  have h₄ := slot_ok v 4 (s:=f) (x:=d) rfl (show d≤B by omega)
  have h₅ := (hx.transfer hv hp).access hs ha h₃ i h₀
  have h₆ := (hy.transfer hv hq).access hs hd h₄ i h₀
  exact subE_ok hs (s:=f) (k:=1) rfl h₅ h₆


end BSV2.Appendix.Product.Machine
