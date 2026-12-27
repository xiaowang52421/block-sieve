import BSV2.GenSpare

/-! Extend an indicated placement to a larger short domain. All new
addresses are taken from the unused part of the range in key order. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}

namespace Book
open Function
variable {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {r : ∀ x, I x ↪ J x} {s : ∀ x, I x ↪ K x}

theorem Sends.pad (hr : D.Sends U (fun x => r x)) (hs : D.Sends V (fun x => s x))
    (le : ∀ x, U.size x ≤ V.size x) :
    ∃ j : ∀ x, J x ↪ K x, U.Sends V (fun x => j x) ∧ ∀ x i, j x (r x i)=s x i := by
  obtain ⟨L,W,e,he,eq,sizes⟩ := hr.extend (r:=r)
  obtain ⟨a,ha,dis⟩ := hs.spare (r:=s) W (fun x => (sizes x).trans_le (le x))
  let v x := Sum.elim (s x) (a x)
  have hv x : Injective (v x) := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl ((s x).injective h)
    · exact (dis x i j h).elim
    · exact (dis x j i h.symm).elim
    exact congrArg Sum.inr ((a x).injective h)
  refine ⟨fun x => (e x).symm.toEmbedding.trans ⟨v x,hv x⟩,
    (he.symm (r:=e)).comp (hs.join ha),?_⟩
  intro x i
  change v x ((e x).symm (r x i))=_
  rw [← eq,(e x).symm_apply_apply]
  rfl

end Book

end BSV2.RAM.Gen
