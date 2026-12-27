import BSV2.LunaReachWeight

/-! Decode an actual grid ordinal one axis at a time. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit SparseCount
variable {A : Type} {Γ : Scope A} {m : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}

theorem Atlas.pointDecode (h : Atlas Γ U)
    (i : ∀ x, Fin (Fintype.card (Address (I x))))
    (ci : Calc Γ (fun x => (i x).val))
    (hw : Wide Γ.toFrame (fun x => Fintype.card (Address (I x)))) :
    h.Point (fun x => (Radix.code (U x)).symm (i x)) := by
  let Y x := (Radix.code (U x)).symm (i x)
  have ha (x : A) (j : Fin (m x)) : 0 < Fintype.card (I x j) :=
    Fintype.card_pos_iff.mpr ⟨Y x j⟩
  have hp (x : A) : 0 < ∏ j, Radix.sizes (I x) j := by
    rw [Radix.size_eq]
    exact Nat.zero_lt_of_lt (i x).isLt
  intro B Δ f t j cj
  have cw := (h.scope t).radixWeight (fun z => ha (f z)) (t.wide hw) j cj
  have cd := ((ci.scope t).quot cw (fun z => Radix.weight_pos (hp (f z)) (j z))).rem
    (h.arity t (j:=j) cj).1 (fun z => ha (f z) (j z))
  apply cd.congr
  intro z
  change Radix.digit (Radix.sizes (I (f z))) (i (f z)).val (j z) =
    ((U (f z) (j z)) (Y (f z) (j z))).val
  simpa only [Y,Equiv.apply_symm_apply] using
    (Radix.code_digit (U (f z)) (Y (f z)) (j z))

end BSV2.RAM.Gen
