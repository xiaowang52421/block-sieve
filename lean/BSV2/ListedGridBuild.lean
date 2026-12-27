import BSV2.ListedGridImage
import BSV2.LunaSelectNetSize
import BSV2.LunaReachNetArity
import BSV2.LunaSectionNetSelectedRun
import BSV2.LunaSectionNetSelectedCalc

/-! A formal interface for listing the selected circuit. The same finite command serves every input, with independent bounds on the word size and the volume-linear time and space. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

open Grid Bank Coding VDense
noncomputable section
variable {α : ℝ} [Fact (1<b)] [∀ x i, DecidableEq (J x i)]
  {d L : A → ℕ} {ps : ∀ x, List (Piece (J x) (AdjoinRoot (Q x)))}
  {axes : ∀ x, Finset (Fin (g x))} {sel : ∀ x, Fin (d x) ≃ ↥(axes x)}
  {W : UniformShear b α} {u : ℕ}

def Builds (W : UniformShear b α) (E : Ext Γ Q) (U : ∀ x, Radix.Letters (J x))
    (ps : ∀ x, List (Piece (J x) (AdjoinRoot (Q x))))
    (sel : ∀ x, Fin (d x) ≃ ↥(axes x)) (k n L t : A → ℕ) (u : ℕ) :=
  ∃ (q : Cmd) (r : ℕ), ∀ x, ∃ w len,
    Cmd.Runs (Γ.mem x) (Γ.regs x) (Γ.words x^r)
      (volume (J x) (sel x)*Γ.control x^r) w q ∧
    Kept (Γ.mem x) (t x) w ∧ len ≤ volume (J x) (sel x)*Γ.control x^r ∧
    Output W (E.basis x) (U x) (ps x) (sel x) (k x) (n x) u (L x) (t x) len w

theorem of_run {len : A → ℕ}
    (h₁ : Task Γ.toFrame (fun x => volume (J x) (sel x)) (fun x w =>
      Kept (Γ.mem x) (t x) w ∧
      Output W (E.basis x) (U x) (ps x) (sel x) (k x) (n x) u (L x) (t x) (len x) w))
    (h₂ : Budget Γ.toFrame (fun x => volume (J x) (sel x)) len) :
    Builds W E U ps sel k n L t u := by
  obtain ⟨q,r,hq⟩ := h₁.uniform
  obtain ⟨a,⟨s,hs⟩,hL⟩ := h₂
  refine ⟨q,max r s,fun x => ?_⟩
  obtain ⟨w,H,hk,ho⟩ := hq x
  have hr := Γ.control.mono x (le_max_left r s)
  have ht := Γ.words.mono x (le_max_left r s)
  exact ⟨w,len x,((raisePeak H ht).mono (Nat.mul_le_mul_left _ hr)),hk,
    (hL x).trans (Nat.mul_le_mul_left _ ((hs x).trans (Γ.control.mono x (le_max_right r s)))),ho⟩

omit [Fact (1<b)] [∀ x i, DecidableEq (J x i)] in
theorem selected_count (h : Atlas Γ U) (sel : ∀ x, Fin (d x) ≃ ↥(axes x)) :
    Short Γ.toFrame d :=
  h.short.mono fun x => by
    have hc := Fintype.card_le_of_injective (fun i => (sel x i).val)
      (fun _ _ h => (sel x).injective (Subtype.ext h))
    simpa only [Fintype.card_fin] using hc

end

end BSV2.RAM.Gen.ListedGrid
