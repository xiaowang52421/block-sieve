import BSV2.AppendixIndexedPassive

/-! Static alphabet maps use fixed finite tables. Whole words are
converted a digit at a time. Address arithmetic may use the full word
bound, but all loops are polynomial in the control base. -/
namespace BSV2.Appendix.Gen.Emit
variable {X D E K : Type} {Γ : Frame X} {m n q : ℕ}
  {r : K ≃ Fin q} {e : D ≃ Fin m} {a : E ≃ Fin n} {t : X → ℕ}

theorem fixed_width (m : ℕ) (h : Wide Γ (fun x => 2^t x)) :
    Wide Γ (fun x => m^t x) := by
  refine (h.raised m).mono (fun x => ?_)
  rw [← pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem Wire.fixed [Fintype D] (e : D ≃ Fin m) (a : E ≃ Fin n) (s : D → E) :
    Wire Γ (fun _ => e) (fun _ => a) (fun _ => s) := by
  intro Y Δ f p i hi
  exact Quick.finite i (fun d => (e d).val) (Fin.val_injective.comp e.injective) hi
    (fun d => (a (s d)).val)

theorem Layout.alphabet [Fintype D] [Fintype E] (e : D ≃ Fin m) (a : E ≃ Fin n)
    (s : D ≃ E) (ht : Brief Γ t) (hw : Wide Γ (fun x => 2^t x)) :
    Layout Γ (fun x => wordCode e (t x)) (fun x => wordCode a (t x))
      (fun x => columnsEquiv s (t x)) :=
  ⟨(Wire.fixed e a s).columns ht (.const m) (.const n) (fixed_width _ hw),
   (Wire.fixed a e s.symm).columns ht (.const n) (.const m) (fixed_width _ hw)⟩

theorem Layout.vector {l : ℕ} [NeZero l] (e : Fin l ≃ Fin m)
    (ht : Brief Γ t) (hw : Wide Γ (fun x => 2^t x)) :
    Layout Γ (fun x => wordCode e (t x)) (fun x => planeOrder l (t x))
      (fun x => vecEquiv l (t x)) := by
  constructor
  · intro Y Δ f p u hu
    apply Coded.plane (ht.scope p) (p.wide (fixed_width _ hw))
    intro Z Ξ g q i hi
    have hd := (Coded.scope hu q).letter (ht.scope (p.trans q)) (.const m) (i:=i) hi
    exact (Wire.fixed e (digitEquiv l).symm (digitEquiv l)).atArg hd
  · intro Y Δ f p u hu
    apply Coded.word (ht.scope p) (.const m) (p.wide (fixed_width _ hw))
    intro Z Ξ g q i hi
    have hd := (Coded.scope hu q).digit (ht.scope (p.trans q)) (i:=i) hi
    exact (Wire.fixed (digitEquiv l).symm e (digitEquiv l).symm).atArg hd

variable {I : X → Type} {p u : X → ℕ} {c : ∀ x, I x ≃ Fin (p x)}
  {d : ∀ x, I x ≃ Fin (u x)}

theorem Pointer.recode {v : ∀ x, Ref (I x)} (h : Pointer Γ c v) (hp : Quick Γ p)
    (hu : Quick Γ u) (hs : Wire Γ c d (fun _ => id)) : Pointer Γ d v := by
  unfold Pointer
  apply h.cases hp
  · exact fun t he => (hu.scope t).congr (fun _ => by rw [he];rfl)
  · exact fun t _ hi he => (hs t hi).num.congr (fun _ => by rw [he];rfl)
  · exact fun t _ hk he => (((hu.scope t).add (.const 1)).add hk).congr
      (fun _ => by rw [he];rfl)

theorem Indexed.recode {P : ∀ x, DAG K (I x) (I x)} (h : Indexed Γ r c c P)
    (hu : Quick Γ u) (hs : Layout Γ c d (fun _ => Equiv.refl _)) :
    Indexed Γ r d d P := by
  refine ⟨hu,hu,h.count,?_,?_⟩
  · intro Y Δ f t i hi
    have hv := h.gate t (i:=i) hi
    exact ⟨hv.a,hv.b,hv.left.recode (h.inputs.scope t) (hu.scope t) (hs.fwd.scope t),
      hv.right.recode (h.inputs.scope t) (hu.scope t) (hs.fwd.scope t)⟩
  · intro Y Δ f t i hi
    exact (h.output t (hs.inv t hi)).recode (h.inputs.scope t) (hu.scope t) (hs.fwd.scope t)

end BSV2.Appendix.Gen.Emit
