import BSV2.GenOrbit
import BSV2.SeedPolynomial

/-! Screening candidate digits. The coefficient at index j is fixed
at step j and later refinements cannot change it. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Seed
variable {A : Type} {Γ : Scope A} {b : ℕ} [Fact b.Prime] {Q : A → (ZMod b)[X]}
  {E : Ext Γ Q} {v : ∀ x, AdjoinRoot (Q x)} {d i : A → ℕ} {a : A → ZMod b}

theorem Elt.screen (h : Elt E v) (cd : Calc Γ d) (hd : Short Γ.toFrame d)
    (ci : Calc Γ i) (hi : ∀ x, i x<d x) (ca : Residue Γ a) :
    Elt E (fun x => Seed.screen (v x) (d x) (i x) (a x)) :=
  h.mul ((Elt.one E).sub (((E.entryAt cd hd ci hi).sub (Elt.scalar E ca)).powConst (b-1)))

theorem Elt.digit (h : Elt E v) (cd : Calc Γ d) (hd : Short Γ.toFrame d)
    (ci : Calc Γ i) (hi : ∀ x, i x<d x) :
    Calc Γ (fun x => Seed.digit (v x) (d x) (i x)) := by
  unfold Seed.digit
  apply Calc.locate (.const b) (.const b)
  intro B Δ f p j cj _
  exact ((h.scope p).screen (cd.scope p) (p.short hd) (ci.scope p)
    (fun _ => hi _) (.ofNat cj)).nonzero

theorem Elt.mark (h : Elt E v) (cd : Calc Γ d) (hd : Short Γ.toFrame d)
    (ci : Calc Γ i) (hi : ∀ x, i x≤d x) :
    Elt E (fun x => (Seed.collect (v x) (d x) (i x)).1) := by
  apply Elt.loop (F:=fun x j => (Seed.collect (v x) (d x) j).1) E ci (hd.mono hi) h
  intro B Δ f p j cj hj t
  have hl y := (hj y).trans_le (hi _)
  have g := t.digit (cd.scope p) (p.short hd) cj hl
  exact t.screen (cd.scope p) (p.short hd) cj hl (.ofNat g)

theorem collect_digit {Q : (ZMod b)[X]} (v : AdjoinRoot Q) {d i n : ℕ} (h : i<n) :
    (Seed.collect v d n).2 i = (Seed.digit (Seed.collect v d i).1 d i : ZMod b) := by
  induction n with
  | zero => omega
  | succ j ih =>
    rw [Seed.collect,Seed.advance]
    by_cases he : i=j
    · subst j; exact Function.update_self ..
    exact (Function.update_of_ne he _ _).trans (ih (by omega))

theorem Elt.digits (h : Elt E v) (cd : Calc Γ d) (hd : Short Γ.toFrame d) :
    Digits Γ d (fun x => (Seed.collect (v x) (d x) (d x)).2) := by
  intro B Δ f p i ci hi
  have t := (h.scope p).mark (cd.scope p) (p.short hd) ci (fun _ => (hi _).le)
  have c := t.digit (cd.scope p) (p.short hd) ci hi
  exact (Residue.ofNat (b:=b) c).val.congr fun y =>
    congrArg ZMod.val (collect_digit (d:=d (f y)) (v (f y)) (hi y)).symm

end BSV2.RAM.Gen
