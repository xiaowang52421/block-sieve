import BSV2.RAMDotRule

/-! Transpose an indexable family of site matrices without copying any input or rebuilding any table. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes Finset
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a n m R : X → ℕ} {v w : ∀ x, V b (L x)} {r : X → ZMod b}

open RowMem
variable {K N U G src dst : X → ℕ}
  {S : ∀ x, Finset (Fin (N x))}
  {W : ∀ x, Fin (N x) → Fin (K x) → Fin (R x) → ZMod b}
  {D : ∀ x, Rows b (L x) (R x*G x) (N x) (U x)}

omit [NeZero b] in
theorem Mixer.Source.transpose {area : X → ℕ} (h : Source Γ dst area N K R S W) :
    Source Γ dst area N R K S (fun x j k r => W x j r k) := by
  refine ⟨h.test,?_⟩
  intro Y Δ f t j k r cj ck cr hj H
  exact h.value t (j:=j) (k:=r) (r:=k) cj cr ck hj H

end BSV2.RAM
