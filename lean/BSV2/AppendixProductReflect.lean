import BSV2.AppendixProductAccess

/-! Reflect the multiplier with packed-zero padding. The final crop
is a plain contiguous copy, even when the two input lengths differ. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}
variable {xs ys : Fin U → V b L} {zs : Fin (2*U) → V b L}
variable {C : Fin U → ZMod b}

def mirrorIndex (n i : Expr) := op .sub (op .sub n (lit 1)) i
def reflectCode := Cmd.save (op .mul (lit 2) (reg 1))
  (stream 4 0 (branch (op .lt (reg 0) (reg 3))
    (indexE 4 (mirrorIndex (reg 3) (reg 0))) (zeroE 2)))
def sliceCode := stream 2 0
  (indexE 2 (op .add (op .sub (reg 1) (lit 1)) (reg 0)))

theorem reflect_ok [NeZero b] (s : Mem) (hs : Space b L B) (hx : Vector m a xs)
    (hu : 0<U) (ha : a+U≤h) (hh : h+2*U≤B) :
    ∃ v, Cmd.Runs m (frame s [L,U,a,h]) B (7+(2*U)*23) v reflectCode ∧
      Keeps h (2*U) m v ∧ Vector v h (deposit flipped xs) := by
  let g := frame s [L,U,a,h]
  let f := push g (2*U)
  have hu' := slot_ok m 1 (s:=g) (x:=U) rfl (show U≤B by omega)
  have hv := mul_ok (lit_ok m g (show 2≤B by omega)) hu' (by omega)
  have step (i : Fin (2*U)) (v : Mem) (hv : Keeps h (2*U) m v) :
      Gets v (push f i.val) B 16 (deposit flipped xs i)
        (branch (op .lt (reg 0) (reg 3))
          (indexE 4 (mirrorIndex (reg 3) (reg 0))) (zeroE 2)) := by
    let z := push f i.val
    have hi := i.isLt
    have h₀ := slot_ok v 0 (s:=z) (x:=i.val) rfl (show i.val≤B by omega)
    have h₃ := slot_ok v 3 (s:=z) (x:=U) rfl (show U≤B by omega)
    have ht := lt_ok h₀ h₃ (by omega)
    rw [flipped_eq]
    split
    next he =>
      rw [ite_eq_left he] at ht
      have h₄ := slot_ok v 4 (s:=z) (x:=a) rfl (show a≤B by omega)
      have hj := sub_ok (sub_ok h₃ (lit_ok v z (show 1≤B by omega))) h₀
      have hx' := (hx.transfer hv (Or.inl ha)).access hs (by omega) h₄
        ⟨U-1-i.val,by omega⟩ hj
      exact (Gets.yes ht one_ne_zero hx' _).mono (by omega)
    next he =>
      rw [ite_eq_right he] at ht
      exact (Gets.no ht _ (zeroE_ok hs (s:=z) (k:=2) rfl v)).mono (by omega)
  obtain ⟨v,hr,hk,hy⟩ := vector_ok (s:=f) (d:=4) (n:=0) hh rfl rfl step
  exact ⟨v,(Cmd.save_ok hv hr).mono (by omega),hk,hy⟩

theorem slice_ok (s : Mem) (hs : Space b L B) (hu : 0<U)
    {z : Fin (2*(2*U)) → V b L} (hx : Vector m a z)
    (ha : a+2*(2*U)≤B) (hh : h+U≤a) :
    ∃ v, Cmd.Runs m (frame s [U,a,h]) B (3+U*16) v sliceCode ∧
      Keeps h U m v ∧ Vector v h (fun i => z (middle i)) := by
  let g := frame s [U,a,h]
  refine vector_ok (s:=g) (a:=h) (U:=U) (d:=2) (n:=0) (t:=9) (by omega) rfl rfl ?_
  intro i v hv
  let f := push g i.val
  have hi := i.isLt
  have h₀ := slot_ok v 0 (s:=f) (x:=i.val) rfl (show i.val≤B by omega)
  have h₁ := slot_ok v 1 (s:=f) (x:=U) rfl (show U≤B by omega)
  have h₂ := slot_ok v 2 (s:=f) (x:=a) rfl (show a≤B by omega)
  have hj := add_ok (sub_ok h₁ (lit_ok v f (show 1≤B by omega))) h₀ (by omega)
  exact (hx.transfer hv (Or.inr hh)).access hs ha h₂ (middle i) hj


end BSV2.Appendix.Product.Machine
