import BSV2.GenArithmetic

/-! Branches have separate domains. An expression in the inactive
branch need not be defined by valid machine operations. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {X : Type} {Γ : Scope X} {a b d : X → ℕ} {P : X → Prop} [DecidablePred P]

theorem Read.cases (h : Read Γ (fun x => if P x then 1 else 0))
    (yes : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      (∀ y, P (f y)) → Calc Δ (fun y => a (f y)))
    (no : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      (∀ y, ¬P (f y)) → Calc Δ (fun y => a (f y))) : Calc Γ a := by
  constructor
  · obtain ⟨i,hi⟩ := (yes (Γ.sub (Subtype.val (p:=P))) (fun x => x.property)).wide
    obtain ⟨j,hj⟩ := (no (Γ.sub (Subtype.val (p:=fun x => ¬P x))) (fun x => x.property)).wide
    refine ⟨max i j,fun x => ?_⟩
    by_cases hx : P x
    · exact (hi ⟨x,hx⟩).trans (Γ.words.mono x (le_max_left i j))
    · exact (hj ⟨x,hx⟩).trans (Γ.words.mono x (le_max_right i j))
  intro Y Δ f p
  obtain ⟨e,B,T,hB,hT,he⟩ := (h (p.trans (Δ.more Δ.free))).realize
  obtain ⟨c,i,hi⟩ := (yes (p.trans (Δ.sub (Subtype.val (p:=fun y => P (f y)))))
    (fun y => y.property)).build.uniform
  obtain ⟨d,j,hj⟩ := (no (p.trans (Δ.sub (Subtype.val (p:=fun y => ¬P (f y)))))
    (fun y => y.property)).build.uniform
  let L y := max (B y) (Δ.words y^max i j)
  let H y := T y + (1+Δ.control y^max i j)
  refine ⟨.branch e c d,L,H,hB.max (Δ.words.bound _),
    hT.add ((Bound.const _).add (Δ.control.bound _)),fun y => ?_⟩
  have E := (he y).expand (le_max_left _ (Δ.words y^max i j))
  change Expr.Runs _ _ _ _ (if P (f y) then 1 else 0) _ at E
  have hu : H y=T y+(1+Δ.control y^max i j) := rfl
  by_cases hy : P (f y)
  · obtain ⟨w,W,hw,hv⟩ := (hi ⟨y,hy⟩).mono
      ((Δ.words.mono y (le_max_left i j)).trans (le_max_right (B y) _))
      (Δ.control.mono y (le_max_left i j))
    rw [ite_eq_left hy] at E
    exact ⟨w,Cmd.yes_ok E (by decide) W d,hw.subset le_rfl (Nat.add_le_add_left (show Δ.control y^max i j ≤ H y by omega) (Δ.free y)),hv⟩
  · obtain ⟨w,W,hw,hv⟩ := (hj ⟨y,hy⟩).mono
      ((Δ.words.mono y (le_max_right i j)).trans (le_max_right (B y) _))
      (Δ.control.mono y (le_max_right i j))
    rw [ite_eq_right hy] at E
    exact ⟨w,Cmd.no_ok E c W,hw.subset le_rfl (Nat.add_le_add_left (show Δ.control y^max i j ≤ H y by omega) (Δ.free y)),hv⟩

theorem Calc.cases (h : Calc Γ (fun x => if P x then 1 else 0))
    (yes : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      (∀ y, P (f y)) → Calc Δ (fun y => a (f y)))
    (no : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      (∀ y, ¬P (f y)) → Calc Δ (fun y => a (f y))) : Calc Γ a := by
  apply h.bind
  intro Y Δ f p e
  exact e.cases (fun q => yes (p.trans q)) (fun q => no (p.trans q))

theorem Calc.branch (h : Calc Γ (fun x => if P x then 1 else 0))
    (yes : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      (∀ y, P (f y)) → Calc Δ (fun y => b (f y)))
    (no : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      (∀ y, ¬P (f y)) → Calc Δ (fun y => d (f y))) :
    Calc Γ (fun x => if P x then b x else d x) :=
  h.cases (fun t ht => (yes t ht).congr fun y => (ite_eq_left (ht y)).symm)
    (fun t ht => (no t ht).congr fun y => (ite_eq_right (ht y)).symm)

end BSV2.RAM.Gen
