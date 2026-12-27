import BSV2.GenTickPairIndex

/-! A directly generated stage of exactly forty ticks: twiddle,
one atomic transform replicated across slices, and the final rotation. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

variable [Fact (1<b)] {z : ∀ x, AdjoinRoot (Q x)} {l : ℕ}

theorem Tape.butterfly (e : UnitOps E) (hl : l=2 ∨ l=3) (hz : Elt E z)
    (cm : Calc Γ m) (sm : Short Γ.toFrame m) (hm : ∀ x, 0<m x) :
    Tape (Book.fin (cm.mul (.const l)) (sm.mul (.const l))) E (fun _ => 40)
      (fun x => Radix.up (m x) l (z x)) := by
  let M := Book.fin cm sm
  let L : Book Γ (fun _ => Fin l) := Book.fixed l
  have h₁ : (M.prod L).Values E
      (fun x i => z x^(i.1.val*i.2.val)) := by
    intro B Δ f t i hi
    have h : ((M.scope t).prod (L.scope t)).Known i := hi
    exact (hz.scope t).pow (h.fst.calc.mul h.snd.calc)
      (((M.scope t).index_short (fun y => (i y).1)).mul
      ((L.scope t).index_short (fun y => (i y).2)))
  have h₂ := (radix e hl (hz.pow cm sm)).copies M
  have h₃ := (scale h₁).seq h₂
  have h₄ := h₃.transport (e:=fun _ => finProdFinEquiv) (U:=Book.fin
    (cm.mul (.const l)) (sm.mul (.const l))) Book.merge
  have h₅ := perm (s:=fun x => (peel (m x) l).trans finProdFinEquiv)
    E (Book.unshuffle cm sm hm l)
  apply (h₄.seq h₅).congr
  intro x a i
  simp only [Function.comp_apply,along,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem Tape.radixStep (e : UnitOps E) (hl : l=2 ∨ l=3) (hz : Elt E z)
    (cm : Calc Γ m) (sm : Short Γ.toFrame m) (hm : ∀ x, 0<m x)
    {r : A → ℕ} (cr : Calc Γ r) (sr : Short Γ.toFrame r)
    {cn : Calc Γ n} {sn : Short Γ.toFrame n} (h : ∀ x, m x*l*r x=n x) :
    Tape (Book.fin cn sn) E (fun _ => 40) (fun x => Radix.step (h x) (z x)) := by
  have v := (butterfly e hl (hz.pow cr sr) cm sm hm).copies (Book.fin cr sr)
  exact v.transport (e:=fun x => Radix.zip (h x))
    (Book.zip (cn:=cm.mul (.const l)) (sn:=sm.mul (.const l)) (cm:=cr) (sm:=sr)
      (cr:=cn) (sr:=sn) h)

end BSV2.RAM.Gen
