import BSV2.AppendixProductGrid

/-! All terminal nodes are handled by a single pair of loops
over the row and output-column numbers, followed by a dot product. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}

def term (b : ℕ) := branch (op .lt (reg 2) (reg 1)) (zeroE 7)
  (mulE b 7 (fetch (reg 10) (reg 9) (reg 3) (reg 1))
    (padded 7 (reg 11) (reg 9) (reg 3) (op .sub (reg 2) (reg 1))))
def school (b : ℕ) := Cmd.save (op .mul (lit 2) (reg 2))
  (paint 6 2 0 (sumE b 5 (reg 7) (term b)))
def schoolTime (b q u : ℕ) := 11+q*(2*u)*(28+u*(44+2*mixCost b))

structure School (b L B q u a d h : ℕ) : Prop where
  space : Space b L B
  rows : 0<q
  order : 0<u
  input : a+q*u≤B
  right : d+q*u≤B
  output : h+q*(2*u)≤B
  first : Apart a (q*u) h (q*(2*u))
  second : Apart d (q*u) h (q*(2*u))

theorem term_ok [NeZero b] (s : Mem) (H : School b L B q u a d h)
    (hx : Stored m a q u X) (hy : Stored m d q u Y)
    (hi : i<q) (hj : j<2*u) (hk : k<u) (y : ℕ) :
    let f := pixel (push (frame s [L,q,u,a,d,h]) (2*u)) q (2*u) i j
    Gets m (push (push f k) y) B (40+mixCost b)
      (if k≤j then X i k * pad u (Y i) (j-k) else 0) (term b) := by
  let g := push (push (pixel (push (frame s [L,q,u,a,d,h]) (2*u)) q (2*u) i j) k) y
  have h₁ := H.input
  have h₂ := H.right
  have h₃ := H.output
  have h₄ := Nat.le_mul_of_pos_left (2*u) H.rows
  have h₅ := Nat.le_mul_of_pos_right q H.order
  have h₆ := H.order
  have hk' := slot_ok m 1 (s:=g) (x:=k) rfl (show k≤B by omega)
  have hj' := slot_ok m 2 (s:=g) (x:=j) rfl (show j≤B by omega)
  have ht := lt_ok hj' hk' (by omega)
  dsimp only
  split
  next hl =>
    rw [ite_eq_right (not_lt.mpr hl)] at ht
    have hi' := slot_ok m 3 (s:=g) (x:=i) rfl (show i≤B by omega)
    have hu := slot_ok m 9 (s:=g) (x:=u) rfl (show u≤B by omega)
    have ha := slot_ok m 10 (s:=g) (x:=a) rfl (show a≤B by omega)
    have hd := slot_ok m 11 (s:=g) (x:=d) rfl (show d≤B by omega)
    have he := fetch_ok H.space hx h₁ ha hu hi' hk' hi hk
    have hf := padded_ok H.space (k:=7) (s:=g) rfl hy h₂ hd hu hi' (sub_ok hj' hk') hi
    exact (Gets.no ht _ (mulE_ok H.space (k:=7) rfl he hf)).mono (by omega)
  next hl =>
    rw [ite_eq_left (lt_of_not_ge hl)] at ht
    exact (Gets.yes ht one_ne_zero (zeroE_ok H.space (k:=7) (s:=g) rfl m) _).mono (by omega)

theorem school_ok [NeZero b] (s : Mem) (H : School b L B q u a d h)
    (hx : Stored m a q u X) (hy : Stored m d q u Y) :
    ∃ v, Cmd.Runs m (frame s [L,q,u,a,d,h]) B (schoolTime b q u) v (school b) ∧
      Keeps h (q*(2*u)) m v ∧ Stored v h q (2*u) (convolve u X Y) := by
  let f := frame s [L,q,u,a,d,h]
  let g := push f (2*u)
  have h₁ := H.output
  have h₂ := Nat.le_mul_of_pos_left (2*u) H.rows
  have h₃ := H.order
  have hu := slot_ok m 2 (s:=f) (x:=u) rfl (show u≤B by omega)
  have hc := mul_ok (lit_ok m f (show 2≤B by omega)) hu (by omega)
  have he (i : ℕ) (hi : i<q) (j : ℕ) (hj : j<2*u) (v : Mem) (hv : Keeps h (q*(2*u)) m v) :
      Gets v (pixel g q (2*u) i j) B (13+u*(44+2*mixCost b))
        (convolve u X Y i j) (sumE b 5 (reg 7) (term b)) := by
    let r := pixel g q (2*u) i j
    have ht := slot_ok v 7 (s:=r) (x:=u) rfl (show u≤B by omega)
    refine (sumE_ok H.space (k:=5) rfl ht
      (fun k => if k≤j then X i k * pad u (Y i) (j-k) else 0) (u:=40+mixCost b)
      (fun k hk a _ => term_ok s H (hx.transfer hv H.first) (hy.transfer hv H.second)
        hi hj hk a)).mono (le_of_eq (by ring))
  obtain ⟨v,hv,hk,hr⟩ := paint_ok (s:=g) (q:=q) (c:=2*u) (a:=h) (d:=6) (r:=2) (h:=0) rfl rfl rfl h₁
    (by omega) (by omega) he
  exact ⟨v,(Cmd.save_ok hc hv).mono (by unfold schoolTime;exact le_of_eq (by ring)),hk,hr⟩


end BSV2.Appendix.Product.Machine
