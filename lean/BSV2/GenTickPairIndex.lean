import BSV2.GenRadixCut

/-! Address changes for the power-of-radix transform in the short
generator. No search beyond an individual small axis is used. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

variable {cn : Calc Γ n} {cm : Calc Γ m} {sn : Short Γ.toFrame n} {sm : Short Γ.toFrame m}

theorem Book.Known.finVal {i : ∀ x, Fin (n x)} (h : (Book.fin cn sn).Known i) :
    Calc Γ (fun x => (i x).val) := h

theorem Book.merge :
    ((Book.fin cn sn).prod (Book.fin cm sm)).Sends
      (Book.fin (cn.mul cm) (sn.mul sm)) (fun _ => finProdFinEquiv) := by
  intro B Δ f t i hi
  exact hi

theorem Book.zip {r : A → ℕ} {cr : Calc Γ r} {sr : Short Γ.toFrame r}
    (h : ∀ x, n x*m x=r x) :
    ((Book.fin cm sm).prod (Book.fin cn sn)).Sends (Book.fin cr sr)
      (fun x => Radix.zip (h x)) := by
  intro B Δ f t i hi
  have hi' : (((Book.fin cm sm).scope t).prod ((Book.fin cn sn).scope t)).Known i := hi
  exact hi'.fst.calc.add ((cm.scope t).mul hi'.snd.calc)

theorem Book.unshuffle (cn : Calc Γ n) (sn : Short Γ.toFrame n) (hn : ∀ x, 0<n x)
    (l : ℕ) :
    let D := Book.fin (cn.mul (.const l)) (sn.mul (.const l))
    D.Sends D (fun x => (peel (n x) l).trans finProdFinEquiv) := by
  intro D B Δ f t i hi
  have c : Calc Δ (fun y => (i y).val) := hi
  have a := c.rem (cn.scope t) (fun _ => hn _)
  have b := c.quot (cn.scope t) (fun _ => hn _)
  exact b.add ((Calc.const l).mul a)

end BSV2.RAM.Gen
