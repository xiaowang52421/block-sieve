import BSV2.GenTickAtom

/-! The two fixed radices now have uniform coefficient and pairing
generators, even when their phases vary with the current input. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

variable [Fact (1<b)] {z : ∀ x, AdjoinRoot (Q x)}

namespace Tape

theorem two (e : UnitOps E) (hz : Elt E z) :
    Tape (Book.fixed 2) E (fun _ => 13) (fun x => dft 2 (z x)) := by
  have h := ((elemAt e (0:Fin 2) 1 (by decide) (.one E)).seq
    (diag (.literal 1) (hz.sub (.one _)))).seq (elemAt e (1:Fin 2) 0 (by decide) (.one E))
  apply h.congr
  intro x a i
  fin_cases i <;> norm_num [elementary,diagAt,dft,Fin.sum_univ_two]
  ring

theorem three (e : UnitOps E) (hz : Elt E z) :
    Tape (Book.fixed 3) E (fun _ => 38) (fun x => dft 3 (z x)) := by
  have h₁ := (elemAt e (0:Fin 3) 1 (by decide) (.one E)).seq
    (elemAt e (0:Fin 3) 2 (by decide) (.one E))
  have u := hz.add (.one E)
  have v := hz.sub (.one E)
  have w := ((hz.powConst 4).sub (.one E)).sub ((u.powConst 2).mul v)
  have h₂ := ((elemAt e (1:Fin 3) 2 (by decide) u).seq
    (diag (.literal 1) v)).seq (diag (.literal 2) w)
  have h₃ := ((elemAt e (2:Fin 3) 1 (by decide) u).seq
    (elemAt e (1:Fin 3) 0 (by decide) (.one E))).seq (elemAt e (2:Fin 3) 0 (by decide) (.one E))
  apply ((h₁.seq h₂).seq h₃).congr
  intro x a i
  fin_cases i <;> norm_num [elementary,diagAt,dft,Fin.sum_univ_three] <;> ring

theorem radix (e : UnitOps E) {l : ℕ} (hl : l=2 ∨ l=3) (hz : Elt E z) :
    Tape (Book.fixed l) E (fun _ => 38) (fun x => dft l (z x)) := by
  rcases hl with rfl|rfl
  · exact (two e hz).grow fun _ => by decide
  exact three e hz

end Tape

end BSV2.RAM.Gen
