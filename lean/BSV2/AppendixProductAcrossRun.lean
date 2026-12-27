import BSV2.AppendixProductAcross

/-! Contiguous output and rightward scratch, with a separate width
bound on each of the two input representations. -/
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


namespace RowsFit
variable [Fact (1<b)] [NeZero L] (env : RowsFit b L B l Q U a d p h)
include env

theorem reduce_ok {x : Plane Q (2*U) → V b L} (s : Mem)
    (hp : p+Q*(2*U)≤h) (ht : Tables m a d U P) (hx : Sheet m p x) :
    ∃ v, Cmd.Runs m (gridRegs s L Q U a d p h) B (gridTime b Q U) v (reduceRows b l) ∧
      Keeps h (gridSize Q U) m v ∧ Sheet v h (fun i : Plane Q U =>
        projectRow L P U (fun j => x (i.1,j)) i.2) := by
  let g := gridRegs s L Q U a d p h
  obtain ⟨hh,hq,_⟩ := env.limits
  have ha := env.inverse
  have hd := env.front
  have hQ : Q*U≤Q*(2*U) := Nat.mul_le_mul_left _ (by omega)
  have h₁ := slot_ok m 1 (s:=g) (x:=Q) rfl hq
  unfold reduceRows gridTime
  rw [show 3=1+2 by decide,add_assoc 1 2]
  refine writeRows (u:=22+reduceTime b U) (k:=reduceSize U) (U:=U) (n:=gridSize Q U)
    h₁ ?_ (by unfold gridSize;omega)
  intro i v hv
  have args := (env.calls s v i.isLt).1
  have ht' := ht.transfer hv ha hd
  have h₁ := row_end p (2*U) i.isLt
  have h₂ := row_end h U i.isLt
  obtain ⟨w,hw,kw,hy⟩ := descend_ok (h:=h+i.val*U) env.fit (push g i.val)
    (by omega) (by omega) (by omega) (by omega) ht'.inverse ht'.front
    ((hx.transfer hv (Or.inl hp)) i)
  exact ⟨w,Cmd.call_ok args hw,kw,hy⟩

theorem lift_ok (s : Mem) (ht : Tables m a d U P) (hx : Sheet m p A) :
    ∃ v, Cmd.Runs m (gridRegs s L Q U a d p h) B (gridTime b Q U) v (liftRows b l) ∧
      Keeps h (gridSize Q U) m v ∧ Sheet v h (fun i : Plane Q (2*U) =>
        liftRow L P U (fun j => A (i.1,j)) i.2) := by
  let g := gridRegs s L Q U a d p h
  obtain ⟨hh,hq,_⟩ := env.limits
  have ha := env.inverse
  have hd := env.front
  have hp := env.first
  have h₁ := slot_ok m 1 (s:=g) (x:=Q) rfl hq
  unfold liftRows gridTime
  rw [show 3=1+2 by decide,add_assoc 1 2]
  refine writeRows (u:=22+reduceTime b U) (k:=reduceSize U) (U:=2*U) (n:=gridSize Q U)
    h₁ ?_ le_rfl
  intro i v hv
  have args := (env.calls s v i.isLt).2
  have ht' := ht.transfer hv ha hd
  have h₁ := row_end p U i.isLt
  have h₂ := row_end h (2*U) i.isLt
  obtain ⟨w,hw,kw,hy⟩ := ascend_ok (h:=h+i.val*(2*U)) env.fit (push g i.val)
    (by omega) (by omega) (by omega) (by omega) ht'.inverse ht'.front
    ((hx.transfer hv (Or.inl hp)) i)
  exact ⟨w,Cmd.call_ok args hw,kw,hy⟩

end RowsFit

end BSV2.Appendix.Product.Machine.Freq
