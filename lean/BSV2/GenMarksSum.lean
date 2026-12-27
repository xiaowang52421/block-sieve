import BSV2.GenMarksDecoder
import BSV2.GenWeights

/-! Sum a variable finite family of residues with no out-of-range oracle access. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Grid.Clock Grid.Clock.Mirror Sync Tensor SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {m n : A → ℕ} {J : A → Type} {D : Book Γ J}
  {i : ∀ x, J x} {M : ∀ x, Match (J x)}

theorem Residue.finSum {b : ℕ} [NeZero b] {F : ∀ x, Fin (m x) → ZMod b}
    (cm : Calc Γ m) (hm : Short Γ.toFrame m)
    (h : ∀ {B : Type} {Δ : Scope B} {f : B → A}, Link Γ Δ f →
      ∀ {i : ∀ y, Fin (m (f y))}, Calc Δ (fun y => (i y).val) →
        Residue Δ (fun y => F (f y) (i y))) :
    Residue Γ (fun x => ∑ i, F x i) := by
  let G (x : A) (i : ℕ) := if hi : i<m x then F x ⟨i,hi⟩ else 0
  apply Residue.congr (Residue.sum (F:=G) cm hm ?_)
  · intro x
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => by simp only [G,i.isLt,↓reduceDIte]
  intro B Δ f t j cj hj
  exact (h t (i:=fun y => ⟨j y,hj y⟩) cj).congr fun y => by simp only [G,hj y,↓reduceDIte]

end BSV2.RAM.Gen
