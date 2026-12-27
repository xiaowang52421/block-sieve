import BSV2.AppendixProductVectorOps

/-! A single calling convention for projection and its transpose:
the reciprocal first, then the original raw polynomial. -/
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

def reduceSize (U : ℕ) := 2*U+pairSize U
def reduceTime (b U : ℕ) := 42+U*(32+mixCost b)+pairTime b U
def descendCode (b l : ℕ) :=
  Cmd.seq (.call [reg 0,reg 1,reg 2,reg 3,op .add (reg 4) (reg 1),plusTwo] (pairCode b l))
    (.call [reg 0,reg 1,reg 4,plusTwo,reg 5] (diffCode b))
def ascendCode (b l : ℕ) :=
  Cmd.seq (.call [reg 0,reg 1,reg 3,reg 2,reg 4,plusTwo] (pairCode b l))
    (.seq (.call [reg 0,reg 1,plusTwo,op .add (reg 5) (reg 1)] (negativeCode b))
      (.call [reg 1,reg 4,reg 5] copyCode))

theorem pairSlots (m s : Mem) (hs : L≤B) (ha : a+U≤h) (hd : d+U≤h)
    (hp : p+U≤h) (hh : h+reduceSize U≤B) (hu : 0<U) :
    let g := pairRegs s L U a d p h
    Runs m g B 1 L (reg 0) ∧ Runs m g B 1 U (reg 1) ∧
    Runs m g B 1 a (reg 2) ∧ Runs m g B 1 d (reg 3) ∧
    Runs m g B 1 p (reg 4) ∧ Runs m g B 1 h (reg 5) ∧
    Runs m g B 5 (h+2*U) plusTwo := by
  let g := pairRegs s L U a d p h
  unfold reduceSize at hh
  have h₁ := slot_ok m 1 (s:=g) (x:=U) rfl (show U≤B by omega)
  have h₅ := slot_ok m 5 (s:=g) (x:=h) rfl (show h≤B by omega)
  exact ⟨slot_ok m 0 (x:=L) rfl hs,h₁,slot_ok m 2 (x:=a) rfl (by omega),
    slot_ok m 3 (x:=d) rfl (by omega),slot_ok m 4 (x:=p) rfl (by omega),h₅,
    add_ok h₅ (mul_ok (lit_ok m g (show 2≤B by omega)) h₁ (by omega)) (by omega)⟩

theorem descend_ok [Fact (1<b)] [NeZero L] (env : Fit b L B l U) (s : Mem)
    (ha : a+U≤h) (hd : d+U≤h) (hp : p+2*U≤h) (hh : h+reduceSize U≤B)
    (hc : Raw m a C) (ht : Raw m d D) (hx : Vector m p zs) :
    ∃ v, Cmd.Runs m (pairRegs s L U a d p h) B (reduceTime b U) v (descendCode b l) ∧
      Keeps h (reduceSize U) m v ∧ Vector v h (descend (spread L C) (spread L D) zs) := by
  let g := pairRegs s L U a d p h
  have h₀ : p+U≤h := by omega
  obtain ⟨c₀,c₁,c₂,c₃,c₄,_,c₆⟩ := pairSlots m s env.space.lanes ha hd h₀ hh env.order
  have hl := result_le c₆
  have hv : h+2*U+pairSize U≤B := by unfold reduceSize at hh;omega
  obtain ⟨v,r,hk,hy⟩ := pair_ok (h:=h+2*U) env g (by omega) (by omega)
    (by omega) hv hc ht hx.high
  have f := add_ok c₄ c₁ (by omega)
  have r₁ := Cmd.call_ok (.cons c₀ (.cons c₁ (.cons c₂ (.cons c₃ (.cons f (.cons c₆ .nil)))))) r
  obtain ⟨v₀,v₁,_,_,v₄,v₅,v₆⟩ := pairSlots v s env.space.lanes ha hd h₀ hh env.order
  have hz := hx.low.transfer hk (Or.inl (by omega))
  have hu : U≤pairSize U := by unfold pairSize;omega
  obtain ⟨z,rz,kz,yz⟩ := diff_ok (h:=h) g env.space (by omega) (by omega) (by omega)
    (Or.inl h₀) (Or.inr (by omega)) hz hy
  have r₂ := Cmd.call_ok (.cons v₀ (.cons v₁ (.cons v₄ (.cons v₆ (.cons v₅ .nil))))) rz
  unfold reduceSize
  refine ⟨z,(Cmd.seq_ok r₁ r₂).mono ?_,
    (hk.subset (by omega) (by omega)).trans (kz.subset le_rfl (by omega)),yz⟩
  unfold reduceTime
  nlinarith only [Nat.zero_le U]


end BSV2.Appendix.Product.Machine
