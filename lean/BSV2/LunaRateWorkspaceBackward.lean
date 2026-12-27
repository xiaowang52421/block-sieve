import BSV2.LunaRateWorkspaceLayers

/-! The inverse transform has the same workspace bound and one extra monomial move. -/
namespace BSV2.Sync
open Matrix
variable {E X : Type} [CommRing E] {d c l q : ℕ}

theorem UnitSpace.toSpace {f : Endo E X} (h : UnitSpace d c f) : Space d c f := by
  intro W _ hw j
  obtain ⟨P,hP,_⟩ := h W hw j
  exact ⟨P,hP⟩

theorem workspace_backward {n : ℕ} (F : Phase E n) (h : Space d c F.forwardMatrix.mulVec) :
    Space (d+1) c F.backwardMatrix.mulVec := by
  let flip : Equiv.Perm (Fin n) := ⟨F.mirror,F.mirror,F.mirror_invol,F.mirror_invol⟩
  have hm : Space 1 c (fun x i => F.inv * x (flip i)) :=
    (Depth.move flip (fun _ => F.inv)).inplace c
  refine (h.seq hm).congr ?_
  intro x i
  change F.inv * F.forwardMatrix.mulVec x (F.mirror i) = _
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,F.inverse_entry,mul_assoc]

theorem workspace_prime_backward (F : Phase E q) (hE : Local E) (hq : q.Prime)
    (hl : l=2 ∨ l=3) (hA : 3<q → Nonempty (Phase E (Workspace.padSize l q))) :
    LayerSpace (2*(2409*(1+Nat.clog 2 q)+1)) (16*q) F.backwardMatrix.mulVec := by
  have hf := (workspace_prime F hE hq hl hA).toSpace
  have hb := workspace_backward F hf
  have hs : Function.Surjective F.backwardMatrix.mulVec := by
    intro y
    refine ⟨F.forwardMatrix.mulVec y, ?_⟩
    rw [Matrix.mulVec_mulVec,F.inverse_product,Matrix.one_mulVec]
  exact (hb.toUnit hs).toLayers

end BSV2.Sync
