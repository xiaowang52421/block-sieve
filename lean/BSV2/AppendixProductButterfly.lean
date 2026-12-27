import BSV2.AppendixProductTurns

/-! A complete Stockham stage including the loop over all frequency
rows of all parent jobs, and all extension coefficients. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {A : ℕ}

def butterfly (b : ℕ) :=
  twiddleE b 6 (reg 12) (reg 8) (reg 9)
    (priorE (reg 8) (reg 11) (reg 10) (reg 3) (reg 1))
    (angleE (reg 8) (reg 11) (reg 3) (reg 1)) (reg 2)

def pass (b : ℕ) := paint 7 1 3 (sumE b 4 (reg 8) (butterfly b))
def passCost (b : ℕ) := 600+6*mixCost b
def passRegs (s : Mem) (L q n c l A a d : ℕ) := frame s [L,q*n,n,c,l,A,a,d]

structure Flight (b L B q n c a d : ℕ) : Prop where
  space : Space b L B
  rank : 0<c
  narrow : c<n
  input : a+q*n*c≤B
  output : d+q*n*c≤B
  separate : Apart a (q*n*c) d (q*n*c)

theorem butterfly_ok [NeZero b] (s : Mem) (env : Flight b L B q n c a d)
    (hs : Stride n A l B) (hx : Stored m a (q*n) c X)
    (hi : i<q*n) (hj : j<c) (hk : k<l) (y : ℕ) :
    let g := pixel (passRegs s L q n c l A a d) (q*n) c i j
    Gets m (push (push g k) y) B (184+mixCost b)
      (twiddle n c (angle n A i k) (X (prior n A l i k)) j) (butterfly b) := by
  let g := push (push (pixel (passRegs s L q n c l A a d) (q*n) c i j) k) y
  have h₁ := env.input
  have h₂ := env.narrow
  have h₃ := hs.room
  have h₄ := hs.positive
  obtain ⟨_,hL,h₅,_⟩ := hs.capacity
  have h₆ := Nat.le_mul_of_pos_right A hL
  have h₇ : l≤3 := by have := hs.small;omega
  have h₈ := Nat.le_mul_of_pos_right (q*n) env.rank
  obtain ⟨r,hr⟩ := hs.split
  have hi' := slot_ok m 3 (s:=g) (x:=i) rfl (show i≤B by omega)
  have hj' := slot_ok m 2 (s:=g) (x:=j) rfl (show j≤B by omega)
  have hk' := slot_ok m 1 (s:=g) (x:=k) rfl (show k≤B by omega)
  have hn := slot_ok m 8 (s:=g) (x:=n) rfl (show n≤B by omega)
  have hc := slot_ok m 9 (s:=g) (x:=c) rfl (show c≤B by omega)
  have hl := slot_ok m 10 (s:=g) (x:=l) rfl (show l≤B by omega)
  have hA := slot_ok m 11 (s:=g) (x:=A) rfl (show A≤B by omega)
  have ha := slot_ok m 12 (s:=g) (x:=a) rfl (show a≤B by omega)
  have hp := hs.prior_ok hn hA hl hi' hk' hi hk (by omega)
  have hz := hs.angle_ok hn hA hi' hk' hk
  exact twiddle_ok env.space (k:=6) rfl hx env.input (by omega) ha hn hc hp hz hj'
    (prior_lt hr h₄ hi hk) hj h₂

theorem pass_ok [NeZero b] (s : Mem) (env : Flight b L B q n c a d)
    (hs : Stride n A l B) (hx : Stored m a (q*n) c X) :
    ∃ v, Cmd.Runs m (passRegs s L q n c l A a d) B (7+q*n*c*passCost b) v (pass b) ∧
      Keeps d (q*n*c) m v ∧ Stored v d (q*n) c (stage n c l A X) := by
  let g := passRegs s L q n c l A a d
  have h₁ := env.narrow
  have h₂ := hs.room
  have h₃ : l≤3 := by have := hs.small;omega
  rw [show passCost b=585+6*mixCost b+15 by unfold passCost;omega]
  unfold pass
  refine paint_ok (s:=g) (q:=q*n) (c:=c) (a:=d) (d:=7) (r:=1) (h:=3)
    (t:=585+6*mixCost b) rfl rfl rfl env.output env.rank (by omega) ?_
  intro i hi j hj v hv
  let f := pixel g (q*n) c i j
  have hl := slot_ok v 8 (s:=f) (x:=l) rfl (show l≤B by omega)
  have h := sumE_ok env.space (k:=4) rfl hl
    (fun k => twiddle n c (angle n A i k) (X (prior n A l i k)) j)
    (u:=184+mixCost b)
    (fun k hk y _ => butterfly_ok s env hs (hx.transfer hv env.separate) hi hj hk y)
  have ht := Nat.mul_le_mul_right (4+(184+mixCost b)+mixCost b) h₃
  exact h.mono (by omega)


end BSV2.Appendix.Product.Machine
