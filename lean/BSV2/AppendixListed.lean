import BSV2.AppendixLocate

/-! The abstract increasing enumeration of active coordinates is
realized by a count of the one bits preceding the given position. -/
namespace BSV2.Appendix.Gen.Emit
open Finset
variable {n : ℕ}

theorem below_const (i : Fin n) : below (fun _ : Fin n => 1) i.val = i.val := by
  rw [← start_eq]
  simp [DAG.start]

theorem mask_member (s : Finset (Fin n)) (i : Fin n) :
    (littleMask n s i).val=1 ↔ i ∈ s := by
  by_cases h : i ∈ s <;> simp [littleMask,h]

theorem listed_lt (s : Finset (Fin n)) (i j : ↥s) :
    (listed s i).val < (listed s j).val ↔ i.val.val < j.val.val :=
  (s.orderIsoOfFin rfl).symm.lt_iff_lt

theorem listed_rank (s : Finset (Fin n)) (i : ↥s) :
    rank (littleMask n s) i.val.val = (listed s i).val := by
  have he : rank (littleMask n s) i.val.val =
      ∑ j ∈ s, if j.val < i.val.val then 1 else 0 := by
    have hf := sum_filter (s:=univ) (fun j => j ∈ s)
      (fun j => if j.val < i.val.val then 1 else (0 : ℕ))
    rw [show univ.filter (fun j => j ∈ s) = s by simp] at hf
    rw [hf]
    unfold rank below
    apply sum_congr rfl
    intro j _
    by_cases h : j ∈ s <;> simp [h,littleMask]
  rw [he,sum_subtype (p:=fun j => j ∈ s) (F:=inferInstance) s (fun _ => Iff.rfl),← below_const (listed s i),below,
    ← Equiv.sum_comp (listed s)]
  simp only [listed_lt]

variable {X : Type} {Γ : Frame X} {t : X → ℕ} {s : ∀ x, Finset (Fin (t x))}

def Selected (Γ : Frame X) (s : ∀ x, Finset (Fin (t x))) :=
  Coded Γ (fun x => binary (t x)) (fun x => littleMask (t x) (s x))

namespace Selected

theorem bits (h : Selected Γ s) :
    Coded Γ (fun x => binary (t x)) (fun x => littleMask (t x) (s x)) := h

theorem scope {Y : Type} {Δ : Frame Y} {f : Y → X} (h : Selected Γ s) (p : View Γ Δ f) :
    Selected Δ (fun y => s (f y)) := h.bits.scope p

theorem card (h : Selected Γ s) (ht : Brief Γ t) :
    Brief Γ (fun x => (s x).card) :=
  (h.bits.pop ht).congr (fun _ => pop_mask _)

theorem member (h : Selected Γ s) (ht : Brief Γ t)
    {i : ∀ x, Fin (t x)} (hi : Quick Γ (fun x => (i x).val)) :
    Test Γ (fun x => i x ∈ s x) :=
  ((Coded.letter (e:=fun _ => Equiv.refl (Fin 2)) h.bits ht (.const 2)
    (i:=i) hi).num.equal (.const 1)).congr (fun _ => mask_member ..)

theorem index (h : Selected Γ s) (ht : Brief Γ t)
    {i : ∀ x, ↥(s x)} (hi : Quick Γ (fun x => (i x).val.val)) :
    Quick Γ (fun x => (listed (s x) (i x)).val) :=
  (h.bits.rank ht hi).num.congr (fun _ => listed_rank ..)

theorem position (h : Selected Γ s) (ht : Brief Γ t)
    {j : ∀ x, Fin (s x).card} (hj : Quick Γ (fun x => (j x).val)) :
    Quick Γ (fun x => ((listed (s x)).symm (j x)).val.val) := by
  let a := fun x => (listed (s x)).symm (j x)
  let P := fun x i => i ∈ s x ∧ rank (littleMask (t x) (s x)) i.val=(j x).val
  have hp (x : X) : Top (Equiv.refl _) (P x) (some (a x).val) := by
    refine ⟨⟨(a x).property,?_⟩,?_⟩
    · rw [listed_rank]
      exact congrArg Fin.val ((listed (s x)).apply_symm_apply (j x))
    · rintro i ⟨hi,he⟩
      have hl := listed_rank (s x) ⟨i,hi⟩
      have hu : (⟨i,hi⟩ : ↥(s x)) = a x :=
        (listed (s x)).injective ((Fin.ext (hl.symm.trans he)).trans
          ((listed (s x)).apply_symm_apply (j x)).symm)
      exact (congrArg (fun u : ↥(s x) => u.val.val) hu).le
  have H : Coded Γ (fun _ => optCode (Equiv.refl _)) (fun x => some (a x).val) := by
    refine Coded.top ht P hp ?_
    intro Y Δ f p i hi
    have hs := h.scope p
    exact (hs.member (ht.scope p) (i:=i) hi).and
      ((hs.bits.rank (ht.scope p) hi).num.equal (hj.scope p))
  exact (H.num.sub (.const 1)).congr (fun _ => rfl)

end Selected
end BSV2.Appendix.Gen.Emit
