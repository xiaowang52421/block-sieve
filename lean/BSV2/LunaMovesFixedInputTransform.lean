import BSV2.LunaMovesFixedInput
import BSV2.LunaScaleFixedPass

/-! Initialize a fixed operand and transform it in place. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.Appendix.Gen.Emit RAM
variable {b l : ℕ} [NeZero b] {X : Type} {Γ : Gen.Emit.Frame X}
  {U a p₀ : X → ℕ} {v : ∀ x, Fin (U x) → ZMod b}

theorem transform (hl : l=2 ∨ l=3) (h : Live origin Γ U)
    (ha : Frozen Γ a) (has : Short Γ a) (hp : Frozen Γ p₀)
    (hv : ∀ x, Machine.Raw (Γ.mem x) (p₀ x) (v x))
    (he : ∀ x, p₀ x + U x ≤ a x) :
    Task Γ (fun _ => 1) (fun x m => Keeps (a x) (bytes (U x)) (Γ.mem x) m ∧
      VecAt m (slot (a x) (width (U x)) (depth (U x))) (width (U x))
        (result l (U x) (coefficient (U x) (v x)))) := by
  refine (Fixed.«initialize» h ha hp hv he).chain ?_
  intro Y Δ f t hm
  have hk (y) : Keeps (a (f y)) (bytes (U (f y))) (Γ.mem (f y)) (Δ.mem y) := by
    apply (hm y).1.subset le_rfl
    apply Nat.add_le_add_left
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hv' : ∀ y, VecAt (Δ.mem y) (a (f y)) (width (U (f y)))
      (coefficient (U (f y)) (v (f y))) := fun y => (hm y).2
  exact (run_front hl (h.trans t) (ha.scope t) (t.short has) hv').weaken
    (fun y m hm' => ⟨(hk y).trans hm'.1,hm'.2⟩)

end BSV2.Appendix.Product.Tape.Fixed
