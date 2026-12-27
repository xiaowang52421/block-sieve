import BSV2.RAMHankelPlan

/-! Truncated and reversed multiplier gives a full Hankel window without circular wraparound. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
variable {b : ℕ} {L M Q U : ℕ} {m w : Mem} {a d p : ℕ}

theorem clip {R : Type} [AddCommMonoid R] {n k : ℕ} (h : k ≤ n)
    (F : Fin n → R) (hf : ∀ i, ¬ i.val < k → F i=0) :
    ∑ i, F i = ∑ i : Fin k, F (i.castLE h) := by
  let e : Fin k ↪ Fin n := ⟨Fin.castLE h, fun i j he => Fin.ext (congrArg (@Fin.val n) he)⟩
  rw [← sum_subset (s₁:=univ.map e) (subset_univ _) (f:=F) ?_,sum_map]
  · rfl
  intro i _ hi
  exact hf i fun ht => hi (mem_map.mpr ⟨⟨_,ht⟩,mem_univ _,Fin.ext rfl⟩)

theorem window {R : Type} [CommRing R] {s k : ℕ} (h : k ≤ s)
    (X Y : Fin (2*s) → R) (K : ℕ → R) (hy : ∀ i, Y i = K (2*s-1-i.val))
    (hx : ∀ i, ¬ i.val < k → X i=0) (r : Fin s) :
    linearProduct (2*s) X Y ⟨2*s-1-r.val,by omega⟩ =
      ∑ j : Fin k, X (j.castLE (show k≤2*s by omega)) * K (r.val+j.val) := by
  unfold linearProduct
  rw [clip (show k≤2*s by omega) _ ?_]
  · refine sum_congr rfl fun j _ => ?_
    let t : Fin (2*s) := ⟨2*s-1-r.val-j.val,by omega⟩
    rw [sum_eq_single_of_mem t (mem_univ _)]
    · rw [hy,ite_eq_left (by simp only [Fin.val_castLE,t];omega),
        show 2*s-1-t.val = r.val+j.val by simp only [t];omega]
    intro i _ hi
    rw [ite_eq_right]
    intro e
    exact hi (Fin.ext (by simp only [Fin.val_castLE] at e; simp only [t]; omega))
  intro i hi
  simp only [hx i hi,zero_mul,ite_self,sum_const_zero]

end BSV2.RAM.Hankel
