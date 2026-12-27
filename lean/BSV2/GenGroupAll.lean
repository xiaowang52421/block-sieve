import BSV2.GenGroupStep
import BSV2.GenGroupOrdinal

/-! Compose the generated components following the book order.
One clock length suffices for every component, regardless of its prime. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}

namespace Bundle

theorem all (D : Book Γ I) (M : ∀ x, Moduli (I x) (N x))
    (c : Calc Γ N) (s : Short Γ.toFrame N) (L : Axes M Q)
    (cn : Calc Γ n) (hn : ∀ x, 0<n x)
    (h : let t := Request.into Γ D.size
         Tape ((letters M c s).scope t) (E.scope t) (fun u => n u.1)
           (fun u => (axisProduct (L u.1) {D.nextKey u}).mulVec)) :
    Tape (letters M c s) E (fun x => D.size x*n x)
      (fun x => (axisProduct (L x) univ).mulVec) := by
  let T x j := (axisProduct (L x) (D.beforeKey x j)).mulVec
  have h₀ (x) : T x 0=id := by
    funext v
    simp [T,D.before_zero,axis_none]
  have h₁ (x) (j : Fin (D.size x)) :
      T x (j.val+1)=(axisProduct (L x) {D.nextKey ⟨x,j⟩}).mulVec ∘ T x j.val := by
    funext v
    obtain ⟨e,g⟩ := D.before_insert x j
    simp only [T,e,insert_axis _ g,Function.comp_apply,Matrix.mulVec_mulVec]
  apply (Tape.cycles (T:=T) cn hn h h₀ h₁).congr
  intro x y i
  simp only [T,D.before_all]

end Bundle

end BSV2.RAM.Gen
