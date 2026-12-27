import BSV2.GenMarksIncoming

/-! Recover the lower representative of an accessible matched letter. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Grid.Clock Grid.Clock.Mirror Sync Tensor SparseCount
variable {A : Type} [Fintype A] [DecidableEq A] (M : Match A)

theorem lower_paired_eq (x : A) :
    lower M.paired x = (predecessor M x).getD x := by
  obtain ⟨⟨j,z⟩,rfl⟩ := M.value_onto x
  have hl : lower M.paired (M.value ⟨j,z⟩) = M.head j := by
    unfold lower zeroAt
    rw [M.on_value]
    rfl
  rw [hl]
  by_cases hz : z.val = 0
  · have hv : M.value ⟨j,z⟩ = M.head j := by simp [Match.value,hz]
    rw [hv]
    have hn : predecessor M (M.head j) = none :=
      predecessor_none.mpr (fun i => M.no_head j i)
    rw [hn]
    rfl
  · rw [predecessor_iff.mpr (M.second hz)]
    rfl

variable {X : Type} {Γ : Scope X} {J : X → Type} [∀ x, Fintype (J x)]
  [∀ x, DecidableEq (J x)] {D : Book Γ J} {i : ∀ x, J x} {N : ∀ x, Match (J x)}

theorem Edges.lowerKnown (h : Edges D N) (hi : D.Known i) :
    D.Known (fun x => lower (N x).paired (i x)) := by
  classical
  have q : D.Maybe (fun x => predecessor (N x) (i x)) := by
    apply D.find
    intro B Δ f t k ck
    exact ((h t ck).test ((hi.calc.scope t).add (.const 1))).congr
      fun y => (link_eq _ _ _ _).trans predecessor_iff.symm
  apply (q.blank.ite hi.calc q.calc).congr
  intro x
  change _ = D.num x (lower (N x).paired (i x))
  rw [lower_paired_eq]
  cases predecessor (N x) (i x) <;> simp [Book.pack]

end BSV2.RAM.Gen


