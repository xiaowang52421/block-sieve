import BSV2.AppendixPowers

/-! The passive-symbol table now has efficient, uniform address
queries. Gate ownership is determined by binary search on weighted
prefix sums. The output mask is read directly from the input symbols. -/
namespace BSV2.Appendix.Gen.Emit
variable {X Y K D : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {q m : ℕ} {t : X → ℕ} {r : K ≃ Fin q} {e : D ≃ Fin m}
  {P : X → ∀ k, PowerTable K D k}

theorem inner_eq {n : ℕ} (w : Fin n → ℕ) (i : Fin (∑ j, w j)) :
    let a := (finSigmaFinEquiv (n:=w)).symm i
    i.val - DAG.start w a.1 = a.2.val := by
  obtain ⟨⟨a,j⟩,rfl⟩ := (finSigmaFinEquiv (n:=w)).surjective i
  dsimp only
  rw [Equiv.symm_apply_apply,DAG.index_eq,Nat.add_sub_cancel_left]

namespace Powers

theorem passiveGate (h : Powers Γ t r e P) (ht : Brief Γ t)
    (hw : Wide Γ (fun x => 2^t x)) (hm : Wide Γ (fun x => (m+1)^t x))
    {i : ∀ x, Fin (passive (P x) (t x)).count} (hi : Quick Γ (fun x => (i x).val)) :
    Fields Γ r (fun x => wordCode (optCode e) (t x))
      (fun x => (passive (P x) (t x)).gate (i x)) := by
  let w := fun x => weight (fun j => (P x j).count) (t x)
  let a := fun x => (finSigmaFinEquiv (n:=w x)).symm (i x)
  have hu : Quick Γ (fun x => (a x).1.val) := h.weights.locate ht hw (z:=i) hi
  have hb := h.weights.start ht hw (i:=fun x => (a x).1) hu
  have hz : Quick Γ (fun x => (a x).2.val) :=
    (hi.sub hb).congr (fun x => inner_eq (w x) (i x))
  have hs := Selected.support (i:=fun x => (a x).1) hu
  have hx := h.subTable ht hm hs
  have hg := hx.gate (.refl Γ) (i:=fun x => (a x).2) hz
  exact hg.offset hx.inputs hx.inputs (Wire.identity _).direct hb

theorem passiveOut (h : Powers Γ t r e P) (ht : Brief Γ t)
    (hw : Wide Γ (fun x => 2^t x)) (hm : Wide Γ (fun x => (m+1)^t x))
    {a : ∀ x, Columns (t x) (Option D)}
    (ha : Coded Γ (fun x => wordCode (optCode e) (t x)) a) :
    Pointer Γ (fun x => wordCode (optCode e) (t x))
      (fun x => (passive (P x) (t x)).output (a x)) := by
  let i := fun x => (extractSymbols (a x)).1
  have hi : Quick Γ (fun x => (i x).val) := (ha.mask ht hw).bits.num
  have hb := h.weights.start ht hw (i:=i) hi
  have hs := Selected.support (i:=i) hi
  have hx := h.subTable ht hm hs
  have ho := hx.output (.refl Γ) (ha.extract ht hw (h.size ht).wide)
  exact ho.offset hx.inputs hx.inputs (Wire.identity _).direct hb

theorem passive (h : Powers Γ t r e P) (ht : Brief Γ t)
    (hw : Wide Γ (fun x => 2^t x)) (hm : Wide Γ (fun x => (m+1)^t x)) :
    Indexed Γ r (fun x => wordCode (optCode e) (t x))
      (fun x => wordCode (optCode e) (t x)) (fun x => Gen.passive (P x) (t x)) := by
  have hn := (Quick.const _).power ht hm
  exact ⟨hn,hn,h.passiveCount ht hw,
    fun _ _ _ p i hi => (h.scope p).passiveGate (ht.scope p) (p.wide hw) (p.wide hm) (i:=i) hi,
    fun _ _ _ p _ ha => (h.scope p).passiveOut (ht.scope p) (p.wide hw) (p.wide hm) ha⟩

end Powers
end BSV2.Appendix.Gen.Emit
