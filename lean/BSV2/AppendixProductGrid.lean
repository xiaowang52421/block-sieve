import BSV2.AppendixProductSum

/-! The same fixed double-index stream is used for schoolbook
multiplication, DFT stages and inter-level packing. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}

def paint (a q c : ℕ) (e : Expr) :=
  Cmd.save (op .mul (reg q) (reg c))
    (RAM.stream (a+1) 0 (save (op .div (reg 0) (reg (c+2)))
      (save (op .mod (reg 1) (reg (c+3))) e)))

def pixel (s : Mem) (q c i j : ℕ) := frame s [j,i,i*c+j,q*c]

theorem paint_ok (hd : s d=a) (hr : s r=q) (hh : s h=c)
    (ha : a+q*c≤B) (hc : 0<c) (hc' : c≤B)
    (he : ∀ i < q, ∀ j < c, ∀ v, Keeps a (q*c) m v →
      Gets v (pixel s q c i j) B t (X i j) e) :
    ∃ v, Cmd.Runs m s B (7+q*c*(t+15)) v (paint d r h e) ∧
      Keeps a (q*c) m v ∧ Stored v a q c X := by
  have hq := Nat.le_mul_of_pos_right q hc
  have hn := mul_ok (slot_ok m r hr (show q≤B by omega)) (slot_ok m h hh hc') (by omega)
  let P := fun i y => Rep (X (i/c) (i%c)) y
  let g := push s (q*c)
  let f := save (op .div (reg 0) (reg (h+2))) (save (op .mod (reg 1) (reg (h+3))) e)
  have step (i : ℕ) (hi : i<q*c) (v : Mem) (hv : Keeps a i m v) (_ : Filled a i P v) :
      ∃ y, Runs v (push g i) B (t+8) y f ∧ P i y := by
    have hl := slot_ok v 0 (s:=push g i) (x:=i) rfl (show i≤B by omega)
    have h₁ := slot_ok v (h+2) (s:=push g i) hh hc'
    have h₂ := slot_ok v 1 (s:=push (push g i) (i/c)) (x:=i) rfl (show i≤B by omega)
    have h₃ := slot_ok v (h+3) (s:=push (push g i) (i/c)) hh hc'
    obtain ⟨y,hy,hx⟩ := he _ ((Nat.div_lt_iff_lt_mul hc).mpr hi) _ (Nat.mod_lt i hc)
      v (hv.subset le_rfl (by omega))
    rw [pixel,Nat.mul_comm _ c,Nat.div_add_mod] at hy
    exact ⟨y,(save_ok (div_ok hl h₁ hc) (save_ok (mod_ok h₂ h₃ hc) hy)).mono (by omega),hx⟩
  obtain ⟨v,hv,hk,hx⟩ := stream_ok (m:=m) (s:=g) (i:=d+1) (j:=0) ha hd rfl P step
  refine ⟨v,(Cmd.save_ok hn hv).mono (le_of_eq (by ring)),hk,fun i hi j hj => ?_⟩
  have hp := hx _ (linear_lt hi hj)
  unfold P at hp
  rw [mul_comm i c,Nat.mul_add_div hc,Nat.div_eq_of_lt hj,add_zero,Nat.mul_add_mod,
    Nat.mod_eq_of_lt hj,← mul_comm i c,← add_assoc] at hp
  exact hp

def blit := paint 0 1 2 (fetch (reg 7) (reg 6) (reg 1) (reg 0))

theorem blit_ok (s : Mem) (hs : Space b L B) (hx : Stored m a q c X)
    (ha : a+q*c≤B) (hd : d+q*c≤B) (h : Apart a (q*c) d (q*c)) (hc : 0<c) (hc' : c≤B) :
    ∃ v, Cmd.Runs m (frame s [d,q,c,a]) B (7+q*c*23) v blit ∧
      Keeps d (q*c) m v ∧ Stored v d q c X := by
  let g := frame s [d,q,c,a]
  refine paint_ok (s:=g) (d:=0) (r:=1) (h:=2) (t:=8) rfl rfl rfl hd hc hc' ?_
  intro i hi j hj v hv
  have hq := Nat.le_mul_of_pos_right q hc
  let f := pixel g q c i j
  exact fetch_ok hs (hx.transfer hv h) ha
    (slot_ok v 7 (s:=f) rfl (by omega)) (slot_ok v 6 rfl hc')
    (slot_ok v 1 (x:=i) rfl (by omega)) (slot_ok v 0 (x:=j) rfl (by omega)) hi hj


end BSV2.Appendix.Product.Machine
