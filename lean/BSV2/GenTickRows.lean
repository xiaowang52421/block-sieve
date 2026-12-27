import BSV2.GenTickFibres

/-! Translate the batch schedule from ordinals to any numbered set of fibres. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

theorem Room.fibres [Fact (1<b)] (h : Room D E n (fun x => 16*D.size x) F)
    (cn : Calc Γ n) (hn : ∀ x, 0<n x) (U : Book Γ J) (hu : ∀ x, 16≤U.size x) :
    Tape (U.prod D) E (fun x => 31*n x)
      (fun x => Sync.copies (X:=J x) (F x)) := by
  let V := Book.fin U.count U.short
  let e x := Equiv.prodCongr (U.key x) (Equiv.refl (I x))
  have he : (U.prod D).Sends (V.prod D) (fun x => e x) := by
    intro B Δ f t i hi
    have v : ((U.scope t).prod (D.scope t)).Known i := hi
    have c : (V.scope t).Known (fun y => U.key (f y) (i y).1) := v.fst
    exact c.pair v.snd
  have w := h.fibres_fin cn hn U.count U.short hu
  apply (w.transport (e:=fun x => (e x).symm) (he.symm (r:=e))).congr
  intro x y i
  simp [along,e,Sync.copies]

end BSV2.RAM.Gen
