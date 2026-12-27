import BSV2.LunaMovesCalcAll

/-! A selected axis is checked by its numerical index. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit BSV2.SparseCount
variable {G b : ℕ} {I : Fin G → Type}

theorem selectedChanges_iff_axis (P : Layer I) (u : Address I) (c : Code G b) :
    SelectedChanges P u c ↔
      ∀ i ∈ codeSet c, P.move i (u i) ≠ u i := by
  constructor
  · intro h i hi
    obtain ⟨_, j, hj⟩ := Finset.mem_filter.mp hi
    exact h j i hj
  · intro h j i hj
    apply h i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj⟩

variable {X : Type} {Γ : Scope X} {g β : X → ℕ}
  {I' : ∀ x, Fin (g x) → Type}

theorem Detect.moveSelected (cg : Calc Γ g) (hg : Short Γ.toFrame g)
    (cβ : Calc Γ β) (hβ : Short Γ.toFrame β)
    (hw : Wide Γ.toFrame (fun x => (g x + 1)^(β x)))
    (k : ∀ x, Fin ((g x + 1)^(β x))) (ck : Calc Γ (fun x => (k x).val))
    (P : ∀ x, Layer (I' x)) (u : ∀ x, Address (I' x))
    (hchange : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      ∀ {i : Y → ℕ}, Calc Δ i → (hi : ∀ y, i y < g (f y)) →
        Detect Δ (fun y =>
          (P (f y)).move ⟨i y, hi y⟩ (u (f y) ⟨i y, hi y⟩) ≠ u (f y) ⟨i y, hi y⟩)) :
    Detect Γ (fun x => SelectedChanges (P x) (u x) (codeDecode (k x))) := by
  classical
  let T (x : X) (i : ℕ) := ∀ hi : i < g x,
    (⟨i, hi⟩ : Fin (g x)) ∈ codeSet (codeDecode (k x)) →
      (P x).move ⟨i, hi⟩ (u x ⟨i, hi⟩) ≠ u x ⟨i, hi⟩
  have h : Detect Γ (fun x => ∀ i < g x, T x i) := by
    apply Detect.forallLt (P:=T) cg hg
    intro Y Δ f p i ci hi
    let a : ∀ y, Fin (g (f y)) := fun y => ⟨i y, hi y⟩
    have hs := Detect.moveAxis (k:=fun y => k (f y)) (i:=a)
      (cg.scope p) (cβ.scope p) (p.short hβ) (p.wide hw) (ck.scope p) ci
    have hc := hchange p ci hi
    exact (hs.and hc.neg).neg.congr fun y => by
      dsimp only [T]
      constructor
      · intro h hlt hsel he
        exact h ⟨hsel, fun hn => hn he⟩
      · intro h hh
        exact hh.2 (h (hi y) hh.1)
  apply h.congr
  intro x
  rw [selectedChanges_iff_axis]
  constructor
  · intro h i hi
    exact h i.val i.isLt i.isLt hi
  · intro h i hi hi' hs
    exact h ⟨i, hi'⟩ hs

end BSV2.RAM.Gen




