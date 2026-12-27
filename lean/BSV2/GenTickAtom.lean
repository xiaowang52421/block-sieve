import BSV2.GenTickScale

/-! Elementary row operations on computably addressed positions. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

variable {s : ∀ x, Equiv.Perm (I x)} {w v : ∀ x, I x → AdjoinRoot (Q x)}
  {M : ∀ x, Match (I x)} {z : ∀ x, AdjoinRoot (Q x)}

theorem Book.Known.single [∀ x, DecidableEq (I x)] (hi : D.Known i) (hj : D.Known j)
    (hn : ∀ x, i x≠j x) : D.Mates (fun x => Match.single (i x) (j x) (hn x)) := by
  intro B Δ f t a ha
  apply ((ha.test (hi.scope t)).ite (hj.scope t).calc (D.count.scope t)).congr
  intro y
  by_cases e : a y=i (f y) <;> simp [Match.single,e,Book.pack,Book.scope,Book.num]
  rfl

theorem Tape.elem [Fact (1<b)] [∀ x, DecidableEq (I x)]
    (e : UnitOps E) (hi : D.Known i) (hj : D.Known j) (hn : ∀ x, i x≠j x)
    (hz : Elt E z) :
    Tape D E (fun _ => 6) (fun x => elementary (i x) (j x) (z x)) := by
  apply (weighted e (hi.single hj hn) (hz.broadcast D)).congr
  intro x a k
  by_cases h : k=i x <;> simp [Match.weighted,Match.single,elementary,h]

theorem Tape.diag [Fact (1<b)] [∀ x, DecidableEq (I x)] (hi : D.Known i) (hz : Elt E z) :
    Tape D E (fun _ => 1) (fun x => diagAt (i x) (z x)) :=
  scale (w:=fun x r => if r=i x then z x else 1)
    fun _ _ _ t _ h => Elt.ite (h.test (hi.scope t)) (hz.scope t) (.one _)

theorem Book.Known.literal {l : ℕ} (i : Fin l) : (Book.fixed (Γ:=Γ) l).Known (fun _ => i) :=
  Calc.const i.val

theorem Tape.elemAt [Fact (1<b)] {l : ℕ} (e : UnitOps E) (i j : Fin l) (hn : i≠j)
    (hz : Elt E z) :
    Tape (Book.fixed l) E (fun _ => 6) (fun x => elementary i j (z x)) :=
  elem e (.literal i) (.literal j) (fun _ => hn) hz

end BSV2.RAM.Gen
