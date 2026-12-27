import BSV2.GenMarksIncoming

/-! Use the words 0, 1, 2 for the signs −1, 0, +1, with exact reversal for the other tail. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Grid.Clock Grid.Clock.Mirror Sync Tensor SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {m n : A → ℕ} {J : A → Type} {D : Book Γ J}
  {i : ∀ x, J x} {M : ∀ x, Match (J x)}

def mark (z : ℤ) := (z+1).toNat

theorem mark_bound {z : ℤ} (h : z≤1) : mark z ≤ 2 := by unfold mark; omega

theorem mark_cast {z : ℤ} (h : -1≤z) : (mark z:ℤ)=z+1 :=
  Int.toNat_of_nonneg (by omega)

theorem mark_neg {z : ℤ} (h : -1≤z) : mark (-z) = 2-mark z := by
  unfold mark
  omega

variable [∀ x, Fintype (J x)] [∀ x, DecidableEq (J x)]

theorem Edges.marked (h : Edges D M) (hi : D.Known i) :
    Calc Γ (fun x => mark (signAt (M x).paired (i x))) := by
  classical
  apply ((h.head hi).ite ((h.none hi).ite (.const 1) (.const 0)) (.const 2)).congr
  intro x
  by_cases e : primary (M x) (i x)
  · rw [ite_eq_left e,sign_head e]
    split <;> rfl
  rw [ite_eq_right e]
  unfold primary at e
  push Not at e
  obtain ⟨y,hy⟩ := e
  rw [sign_tail hy]
  rfl

end BSV2.RAM.Gen
