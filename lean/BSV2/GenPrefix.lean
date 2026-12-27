import BSV2.GenProduct

/-! First failed product test. All list entries are positive, so a
prefix that is already too large cannot re-enter the permitted range. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Supply Seed
variable {A : Type} {Γ : Scope A} {a w : A → ℕ} {s : A → List ℕ}

theorem prefix_take {s t : List ℕ} (h : t <+: s) : s.take t.length = t := by
  obtain ⟨r,rfl⟩ := h
  simp

theorem prefix_at {s : List ℕ} (hs : ∀ q ∈ s, 0<q) (w a : ℕ) {i : ℕ} (hi : i<s.length) :
    i < (takeProduct w a s).length ↔ a*(s.take (i+1)).prod ≤ w := by
  induction s generalizing a i with
  | nil => simp at hi
  | cons q s ih =>
    have h := fun z hz => hs z (List.mem_cons_of_mem q hz)
    rw [takeProduct,List.take_succ_cons,List.prod_cons,← Nat.mul_assoc]
    split
    next hx =>
      cases i with
      | zero => simp [hx]
      | succ j =>
        rw [List.length_cons,Nat.succ_lt_succ_iff]
        exact ih h (a*q) (Nat.lt_of_succ_lt_succ hi)
    next hx =>
      have ht : 0<(s.take i).prod := List.prod_pos fun z hz => h z (List.mem_of_mem_take hz)
      have H := (not_le.mp hx).trans_le (Nat.le_mul_of_pos_right _ ht)
      simp only [List.length_nil,Nat.not_lt_zero,not_le.mpr H]

theorem prefix_length (s : List ℕ) (hs : ∀ q ∈ s, 0<q) (w a : ℕ) :
    (takeProduct w a s).length =
      locate s.length (fun i => w < min (a*(s.take (i+1)).prod) (w+1)) := by
  let P i := w < min (a*(s.take (i+1)).prod) (w+1)
  let k := (takeProduct w a s).length
  have hl : k ≤ s.length := (prefix_sub ..).length_le
  have he i (hi : i<s.length) : i < k ↔ ¬P i := by
    simp only [k,P,prefix_at hs w a hi,lt_min_iff,Nat.lt_succ_self,and_true,not_lt]
  change k = locate s.length P
  apply le_antisymm
  · by_contra! ht
    exact (he _ (ht.trans_le hl)).mp ht (locate_lt (ht.trans_le hl))
  rcases hl.eq_or_lt with eq|lt
  · rw [eq]; exact locate_bound ..
  exact locate_le lt (by by_contra ht; exact (lt_irrefl _) ((he _ lt).mpr ht))

theorem Seq.prefix (l : Seq Γ s) (hs : ∀ x q, q ∈ s x → 0<q)
    (ca : Calc Γ a) (cw : Calc Γ w) :
    Seq Γ (fun x => takeProduct (w x) (a x) (s x)) := by
  have c : Calc Γ (fun x => (takeProduct (w x) (a x) (s x)).length) := by
    have he x := prefix_length (s x) (hs x) (w x) (a x)
    simp_rw [he]
    apply l.length.locate l.small
    intro B Δ f t i ci hi
    have v := l.caps hs ca (cw.add (.const 1)) t (ci.add (.const 1))
      fun y => Nat.succ_lt_succ (hi y)
    exact (cw.scope t).less v
  exact (l.take c).congr fun _ => prefix_take (prefix_sub ..)

end BSV2.RAM.Gen
