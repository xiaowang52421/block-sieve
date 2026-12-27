import BSV2.AppendixProductExtensionCost

/-! Lane-independent multiplication. The raw coefficient vector is
broadcast into temporary storage each time, including on tail blocks. -/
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
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {W : PowerVec (ZMod b) E U}

def constantCode (b l : ℕ) :=
  Cmd.seq (.call [reg 0,reg 1,reg 4,reg 6] spreadCode)
    (.call [reg 0,reg 1,reg 2,reg 3,reg 6,reg 5,op .add (reg 6) (reg 1),reg 7]
      (extension b l))

def constSize (U : ℕ) := U+extSize U
def constTime (b U : ℕ) := 29+20*U+extTime b U
def constCoeff (b : ℕ) := 49+extCoeff b

theorem const_bound (b : ℕ) (hu : 0<U) :
    constTime b U ≤ constCoeff b*U*(bits U)^32 := by
  have h := Nat.le_mul_of_pos_right U (Nat.pow_pos (n:=32) (bits_pos U))
  unfold constTime constCoeff
  nlinarith only [hu,h,ext_bound b hu]

theorem constant_ok [Fact (1<b)] [NeZero L] (env : Cell b L B l U a d p t h)
    (s : Mem) (rev : Bool) (hh : h+constSize U≤B) (ht : Tables m a d U P)
    (hx : Raw m p C) (hy : Vector m t ys) :
    ∃ v, Cmd.Runs m (extRegs s L U a d p t h rev) B (constTime b U) v (constantCode b l) ∧
      Keeps h (constSize U) m v ∧
      Vector v (h+U) (extensionResult P rev (spread L C) ys) := by
  let g := extRegs s L U a d p t h rev
  have ha := env.inverse
  have hd := env.front
  have hp := env.first
  have ht' := env.second
  unfold constSize at hh
  obtain ⟨c₀,c₁,_,_,c₄,_,c₆,_⟩ := env.slots s m rev
  obtain ⟨v,hv,hk,hxv⟩ := spread_ok (d:=h) g env.fit.space hx (by omega)
    (by omega) (Or.inl hp)
  have r₁ := Cmd.call_ok (.cons c₀ (.cons c₁ (.cons c₄ (.cons c₆ .nil)))) hv
  obtain ⟨v₀,v₁,v₂,v₃,_,v₅,v₆,v₇,_⟩ := env.slots s v rev
  have ec : Cell b L B l U a d h t (h+U) :=
    ⟨env.fit,by omega,by omega,le_rfl,by omega,by omega⟩
  obtain ⟨w,hw,kw,hy'⟩ := ec.extension_ok g rev (ht.transfer hk ha hd) hxv
    (hy.transfer hk (Or.inl ht'))
  have f := add_ok v₆ v₁ (by omega)
  have r₂ := Cmd.call_ok (.cons v₀ (.cons v₁ (.cons v₂ (.cons v₃ (.cons v₆
    (.cons v₅ (.cons f (.cons v₇ .nil)))))))) hw
  unfold constSize
  exact ⟨w,(Cmd.seq_ok r₁ r₂).mono (by unfold constTime;omega),
    (hk.subset le_rfl (by omega)).trans (kw.subset (by omega) (by omega)),hy'⟩

theorem scale_const [Fact (1<b)] [NeZero L] {c : E} (env : Cell b L B l U a d p t h)
    (s : Mem) (rev : Bool) (hh : h+constSize U≤B) (ht : Tables m a d U W.relation)
    (hx : Raw m p (W.encode c)) (hy : Vector m t ys) :
    ∃ v, Cmd.Runs m (extRegs s L U a d p t h rev) B
          (constCoeff b*U*(bits U)^32) v (constantCode b l) ∧
      Keeps h (constSize U) m v ∧
      Vector v (h+U) (fun i r => (act W rev c).mulVec (lane ys r) i) := by
  obtain ⟨v,hv,hk,hr⟩ := constant_ok env s rev hh ht hx hy
  refine ⟨v,hv.mono (const_bound _ env.order),hk,?_⟩
  have he : extensionResult W.relation rev (spread L (W.encode c)) ys =
      (fun i r => (act W rev c).mulVec (lane ys r) i) := by
    funext i r
    have hh' := act_lanes W env.order rev (spread L (W.encode c)) ys r
    rw [show lane (spread L (W.encode c)) r=W.encode c by rfl,W.decode_encode] at hh'
    exact congrFun hh' i
  rwa [← he]


end BSV2.Appendix.Product.Machine
