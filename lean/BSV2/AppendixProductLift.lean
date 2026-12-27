import BSV2.AppendixProductDirections

/-! The transposed reduction copies the low half and writes the
negated double product to the high half. The two raw tables are
retained and are lane-independent. -/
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

theorem ascend_ok [Fact (1<b)] [NeZero L] (env : Fit b L B l U) (s : Mem)
    (ha : a+U≤h) (hd : d+U≤h) (hp : p+U≤h) (hh : h+reduceSize U≤B)
    (hc : Raw m a C) (ht : Raw m d D) (hx : Vector m p xs) :
    ∃ v, Cmd.Runs m (pairRegs s L U a d p h) B (reduceTime b U) v (ascendCode b l) ∧
      Keeps h (reduceSize U) m v ∧ Vector v h (ascend (spread L C) (spread L D) xs) := by
  let g := pairRegs s L U a d p h
  obtain ⟨c₀,c₁,c₂,c₃,c₄,_,c₆⟩ := pairSlots m s env.space.lanes ha hd hp hh env.order
  have hl := result_le c₆
  have hv : h+2*U+pairSize U≤B := by unfold reduceSize at hh;omega
  obtain ⟨v,r,hk,hy⟩ := pair_ok (h:=h+2*U) env g (by omega) (by omega)
    (by omega) hv ht hc hx
  have r₁ := Cmd.call_ok (.cons c₀ (.cons c₁ (.cons c₃ (.cons c₂ (.cons c₄ (.cons c₆ .nil)))))) r
  obtain ⟨v₀,v₁,_,_,_,v₅,v₆⟩ := pairSlots v s env.space.lanes ha hd hp hh env.order
  have hu : U≤pairSize U := by unfold pairSize;omega
  obtain ⟨z,rz,kz,yz⟩ := negative_ok (h:=h+U) g env.space
    (by omega) (by omega) (Or.inr (by omega)) hy
  have f := add_ok v₅ v₁ (by omega)
  have r₂ := Cmd.call_ok (.cons v₀ (.cons v₁ (.cons v₆ (.cons f .nil)))) rz
  obtain ⟨_,z₁,_,_,z₄,z₅,_⟩ := pairSlots z s env.space.lanes ha hd hp hh env.order
  have hz := (hx.transfer hk (Or.inl (by omega))).transfer kz (Or.inl (by omega))
  obtain ⟨w,rw',kw,yw⟩ := copy_ok (h:=h) g env.space (by omega) (by omega) (Or.inl hp) hz
  have r₃ := Cmd.call_ok (.cons z₁ (.cons z₄ (.cons z₅ .nil))) rw'
  unfold reduceSize
  exact ⟨w,(Cmd.seq_ok r₁ (Cmd.seq_ok r₂ r₃)).mono (by unfold reduceTime;exact le_of_eq (by ring)),
    (hk.subset (by omega) (by omega)).trans ((kz.subset (by omega) (by omega)).trans
      (kw.subset le_rfl (by omega))),yw.join (yz.transfer kw (Or.inr le_rfl))⟩

structure Tables (m : Mem) (a d U : ℕ) (P : Polynomial (ZMod b)) : Prop where
  degree : P.natDegree=U
  front : Raw m d (forward P U)
  inverse : Raw m a (reciprocal P U)

theorem Tables.transfer (hx : Tables m a d U P) (hv : Keeps h n m v)
    (ha : a+U≤h) (hd : d+U≤h) : Tables v a d U P :=
  ⟨hx.degree,hx.front.transfer hv (Or.inl hd),hx.inverse.transfer hv (Or.inl ha)⟩

theorem prepare [NeZero b] (s : Mem) (hb : ModFits b B)
    (hx : Raw m d (forward P U)) (hd : d+U≤a) (hh : a+U≤B) (hp : P.natDegree=U) :
    ∃ v, Cmd.Runs m (frame s [U,d,a]) B (inverseTime U) v (inverseSeries b) ∧
      Keeps a U m v ∧ Tables v a d U P := by
  obtain ⟨v,hv,hk,hy⟩ := inverseSeries_ok s hb hx hd hh hp
  exact ⟨v,hv,hk,hp,hx.transfer hk (Or.inl hd),hy⟩


end BSV2.Appendix.Product.Machine
