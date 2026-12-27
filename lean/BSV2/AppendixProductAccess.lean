import BSV2.AppendixProductTranspose

/-! Finite vectors in packed and unpacked formats. The same access
rules are used for transposition and extension coefficients. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}
variable {xs ys : Fin U → V b L} {zs : Fin (2*U) → V b L}
variable {C : Fin U → ZMod b}

theorem Vector.transfer (hx : Vector m a xs) (hv : Keeps d n m v)
    (hs : Apart a U d n) : Vector v a xs := by
  intro i
  have := i.isLt
  unfold Apart at hs
  rw [hv _ (by omega)]
  exact hx i

theorem Vector.access (hx : Vector m a xs) (hs : Space b L B) (ha : a+U≤B)
    (h₁ : Runs m s B t a e) (i : Fin U) (h₂ : Runs m s B u i.val f) :
    Gets m s B (t+u+2) (xs i) (Expr.load (op .add e f)) := by
  have hi := i.isLt
  exact ⟨_,(Expr.load_ok (add_ok h₁ h₂ (by omega))
    ((hx i).1.le.trans hs.fits)).mono (by omega),hx i⟩

theorem vector_ok (ha : a+U≤B) (hd : s d=a) (hn : s n=U)
    (step : ∀ i : Fin U, ∀ v, Keeps a U m v →
      Gets v (push s i.val) B t (xs i) e) :
    ∃ v, Cmd.Runs m s B (3+U*(t+7)) v (stream d n e) ∧ Keeps a U m v ∧ Vector v a xs := by
  let P (i x : ℕ) := ∀ hi : i<U, Rep (xs ⟨i,hi⟩) x
  have hs (i : ℕ) (hi : i<U) (v : Mem) (hv : Keeps a i m v) (_ : Filled a i P v) :
      ∃ x, Runs v (push s i) B t x e ∧ P i x := by
    obtain ⟨x,hx,hr⟩ := step ⟨i,hi⟩ v (hv.subset le_rfl (by omega))
    exact ⟨x,hx,fun _ => hr⟩
  obtain ⟨v,hv,hk,hp⟩ := stream_ok ha hd hn P hs
  exact ⟨v,hv,hk,fun i => hp _ i.isLt i.isLt⟩

def Raw (m : Mem) (a : ℕ) (C : Fin U → ZMod b) :=
  ∀ i, m (a+i.val)=(C i).val
def spread (L : ℕ) (C : Fin U → ZMod b) (i : Fin U) : V b L := fun _ => C i
def spreadCode := stream 3 1 (broadcast 1 (indexE 3 (reg 0)))

theorem Raw.transfer (hx : Raw m a C) (hv : Keeps d n m v)
    (hs : Apart a U d n) : Raw v a C := by
  intro i
  have := i.isLt
  unfold Apart at hs
  rw [hv _ (by omega)]
  exact hx i

theorem Raw.access [NeZero b] (hx : Raw m a C) (hb : b≤B) (ha : a+U≤B)
    (h₁ : Runs m s B t a e) (i : Fin U) (h₂ : Runs m s B u i.val f) :
    Runs m s B (t+u+2) (C i).val (Expr.load (op .add e f)) := by
  have hi := i.isLt
  exact (read_ok (add_ok h₁ h₂ (by omega)) (hx i) ((ZMod.val_lt _).le.trans hb)).mono (by omega)

theorem spread_ok [NeZero b] (s : Mem) (hs : Space b L B) (hx : Raw m a C)
    (ha : a+U≤B) (hd : d+U≤B) (hh : Apart a U d U) :
    ∃ v, Cmd.Runs m (frame s [L,U,a,d]) B (3+U*20) v spreadCode ∧
      Keeps d U m v ∧ Vector v d (spread L C) := by
  let g := frame s [L,U,a,d]
  refine vector_ok (s:=g) (d:=3) (n:=1) (t:=13) hd rfl rfl ?_
  intro i v hv
  have hi := i.isLt
  let f := push g i.val
  have h₀ := slot_ok v 0 (s:=f) (x:=i.val) rfl (show i.val≤B by omega)
  have h₃ := slot_ok v 3 (s:=f) (x:=a) rfl (show a≤B by omega)
  exact broadcast_gets hs (s:=f) (k:=1) rfl ((hx.transfer hv hh).access hs.base ha h₃ i h₀)


end BSV2.Appendix.Product.Machine
