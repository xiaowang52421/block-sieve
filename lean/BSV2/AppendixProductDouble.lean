import BSV2.AppendixProductMirror

/-! Two successive reversed multiplications. The full scratch
area of the first call is available again during the second. -/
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

def pairRegs (s : Mem) (L U a d p h : ℕ) := frame s [L,U,a,d,p,h]
def plusTwo := op .add (reg 5) (op .mul (lit 2) (reg 1))
def pairSize (U : ℕ) := 2*U+9*U^2
def pairTime (b U : ℕ) := 28+2*mirrorTime b U
def pairCode (b l : ℕ) :=
  Cmd.seq (.call [reg 0,reg 1,reg 2,reg 4,plusTwo] (mirrorCode b l))
    (.call [reg 0,reg 1,reg 3,plusTwo,reg 5] (mirrorCode b l))

theorem pair_ok [Fact (1<b)] [NeZero L] (env : Fit b L B l U) (s : Mem)
    (ha : a+U≤h) (hd : d+U≤h) (hp : p+U≤h) (hh : h+pairSize U≤B)
    (hc : Raw m a C) (ht : Raw m d D) (hx : Vector m p xs) :
    ∃ v, Cmd.Runs m (pairRegs s L U a d p h) B (pairTime b U) v (pairCode b l) ∧
      Keeps h (pairSize U) m v ∧ Vector v h (double (spread L C) (spread L D) xs) := by
  let g := pairRegs s L U a d p h
  have hu := env.order
  have hs := Nat.le_self_pow (by decide : 2≠0) U
  unfold pairSize at hh
  have h₀ := slot_ok m 0 (s:=g) (x:=L) rfl env.space.lanes
  have h₁ := slot_ok m 1 (s:=g) (x:=U) rfl (show U≤B by omega)
  have h₂ := slot_ok m 2 (s:=g) (x:=a) rfl (show a≤B by omega)
  have h₄ := slot_ok m 4 (s:=g) (x:=p) rfl (show p≤B by omega)
  have h₅ := slot_ok m 5 (s:=g) (x:=h) rfl (show h≤B by omega)
  have h₆ := add_ok h₅ (mul_ok (lit_ok m g (show 2≤B by omega)) h₁ (by omega)) (by omega)
  obtain ⟨v,hv,hkv,hxv⟩ := mirror_ok_raw (h:=h+2*U) env g (by omega)
    (by omega) (by omega) (Or.inl (by omega)) hc hx
  have r₁ := Cmd.call_ok (.cons h₀ (.cons h₁ (.cons h₂ (.cons h₄ (.cons h₆ .nil))))) hv
  have ht' := ht.transfer hkv (Or.inl (by omega))
  obtain ⟨z,hz,hkz,hy⟩ := mirror_ok_raw env g hd (by omega) (by omega) (Or.inr le_rfl) ht' hxv
  have hv₀ := slot_ok v 0 (s:=g) (x:=L) rfl env.space.lanes
  have hv₁ := slot_ok v 1 (s:=g) (x:=U) rfl (show U≤B by omega)
  have hv₃ := slot_ok v 3 (s:=g) (x:=d) rfl (show d≤B by omega)
  have hv₅ := slot_ok v 5 (s:=g) (x:=h) rfl (show h≤B by omega)
  have hv₆ := add_ok hv₅ (mul_ok (lit_ok v g (show 2≤B by omega)) hv₁ (by omega)) (by omega)
  have r₂ := Cmd.call_ok (.cons hv₀ (.cons hv₁ (.cons hv₃ (.cons hv₆ (.cons hv₅ .nil))))) hz
  unfold pairSize
  exact ⟨z,(Cmd.seq_ok r₁ r₂).mono (by unfold pairTime;omega),
    (hkv.subset (by omega) (by omega)).trans (hkz.subset le_rfl (by omega)),hy⟩

theorem Vector.low (hv : Vector m p zs) : Vector m p (low zs) := fun i => hv (fst i)

theorem Vector.high (hv : Vector m p zs) : Vector m (p+U) (high zs) := by
  intro i
  rw [add_assoc]
  exact hv (snd i)

theorem Vector.join (hx : Vector m p xs) (hy : Vector m (p+U) ys) :
    Vector m p (Monic.join xs ys) := by
  intro i
  unfold Monic.join
  split
  next h => exact hx ⟨_,h⟩
  next h =>
    have hi := i.isLt
    have hh := hy ⟨i.val-U,by omega⟩
    dsimp only at hh
    rw [show p+U+(i.val-U)=p+i.val by omega] at hh
    exact hh


end BSV2.Appendix.Product.Machine
