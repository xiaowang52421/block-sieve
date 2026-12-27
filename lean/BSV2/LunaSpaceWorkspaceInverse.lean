import BSV2.Workspace
import BSV2.Chirp

/-! Surjectivity of Fourier maps and their extensions by identity. -/
namespace BSV2.Sync
variable {E X W : Type}

theorem onEmbed_surjective (j : X ↪ W) (f : Endo E X) (hf : Function.Surjective f) :
    Function.Surjective (onEmbed j f) := by
  classical
  intro y
  obtain ⟨v,hv⟩ := hf (y ∘ j)
  refine ⟨onEmbed j (fun _ => v) y, ?_⟩
  funext w
  by_cases hw : ∃ i, j i=w
  · obtain ⟨i,rfl⟩ := hw
    rw [embed_at]
    have he : (onEmbed j (fun _ => v) y ∘ j) = v :=
      funext fun i => embed_at j (fun _ => v) y i
    rw [he,hv]
    rfl
  · rw [embed_off _ _ _ (not_exists.mp hw),embed_off _ _ _ (not_exists.mp hw)]

end BSV2.Sync

namespace BSV2.Phase
variable {E : Type} [CommRing E] {n : ℕ}

theorem forward_surjective (F : Phase E n) : Function.Surjective F.forwardMatrix.mulVec := by
  intro y
  refine ⟨F.backwardMatrix.mulVec y, ?_⟩
  rw [Matrix.mulVec_mulVec,F.product_inverse,Matrix.one_mulVec]

end BSV2.Phase
