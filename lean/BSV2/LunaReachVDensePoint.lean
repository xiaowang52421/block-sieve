import BSV2.LunaReachDecode

/-! Recover a grid point from its calculable ordinal. -/
namespace BSV2.RAM.Gen
open BSV2.Appendix.Gen.Emit SparseCount
variable {A : Type} {Γ : Scope A} {m : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x j, Fintype (I x j)]
  {U : ∀ x, Radix.Letters (I x)}

theorem Atlas.pointOfNumber (h : Atlas Γ U) (Y : ∀ x, Address (I x))
    (cy : Calc Γ (fun x => (Radix.code (U x) (Y x)).val))
    (hw : Wide Γ.toFrame (fun x => Fintype.card (Address (I x)))) :
    h.Point Y := by
  have q := h.pointDecode (fun x => Radix.code (U x) (Y x)) cy hw
  simpa only [Equiv.symm_apply_apply] using q

theorem Atlas.pointOfDigits (h : Atlas Γ U) (Y : ∀ x, Address (I x))
    (cy : Calc Γ (fun x => Radix.number (Radix.sizes (I x))
      (fun j => ((U x j) (Y x j)).val)))
    (hw : Wide Γ.toFrame (fun x => Fintype.card (Address (I x)))) :
    h.Point Y :=
  h.pointOfNumber Y cy hw

end BSV2.RAM.Gen
