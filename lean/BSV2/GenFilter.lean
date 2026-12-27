import BSV2.GenAssemble

/-! Counting and selecting the members of a filtered interval in
increasing order. The predicate is itself a bounded RAM computation. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit

def selected (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :=
  (List.range n).filter (fun i => decide (P i))

section
variable {P : ℕ → Prop} [DecidablePred P] {n j : ℕ}

theorem selected_bound : (selected P n).length ≤ n := by
  unfold selected
  exact (List.length_filter_le ..).trans_eq List.length_range

theorem selected_step (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    selected P (n+1) = if P n then selected P n ++ [n] else selected P n := by
  by_cases h : P n <;> simp [selected,List.range_succ,h]

theorem selected_lb (P : ℕ → Prop) [DecidablePred P] (n j : ℕ) : item (selected P n) j ≤ n := by
  by_cases hj : j<(selected P n).length
  · exact (List.mem_range.mp (List.mem_filter.mp (item_mem hj)).1).le
  simp only [item,List.getD_eq_getElem?_getD,List.getElem?_eq_none (not_lt.mp hj),
    Option.getD_none,Nat.zero_le]

theorem item_concat (s : List ℕ) (n j : ℕ) :
    item (s++[n]) j = if j=s.length then n else item s j := by
  unfold item
  simp only [List.getD_eq_getElem?_getD]
  rcases lt_trichotomy j s.length with h|h|h
  · rw [List.getElem?_append_left h,ite_eq_right h.ne]
  · subst j; simp
  · rw [List.getElem?_eq_none (by rw [List.length_append]; simp; omega),
      ite_eq_right h.ne',List.getElem?_eq_none h.le]

theorem selected_sort (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Finset.range n).filter P).sort (· ≤ ·) = selected P n := by
  have h : (Finset.range n).filter P = (selected P n).toFinset := by
    ext i
    simp only [selected,List.mem_toFinset,List.mem_filter,List.mem_range,Finset.mem_filter,
      Finset.mem_range,decide_eq_true_eq]
  rw [h]
  apply (List.toFinset_sort _ (List.nodup_range.filter _)).mpr
  exact (List.pairwise_lt_range.imp Nat.le_of_lt).filter _

end

variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A} {n : A → ℕ}
  {P : A → ℕ → Prop} [∀ x, DecidablePred (P x)]

def Criteria (Γ : Scope A) (n : A → ℕ) (P : A → ℕ → Prop) :=
  ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, Link Γ Δ f →
    ∀ ⦃i : B → ℕ⦄, Calc Δ i → (∀ y, i y<n (f y)) → Detect Δ (fun y => P (f y) (i y))

omit [∀ x, DecidablePred (P x)] in
theorem Criteria.scope (h : Criteria Γ n P) (p : Link Γ Δ f) :
    Criteria Δ (fun y => n (f y)) (fun y => P (f y)) := fun _ _ _ q => h (p.trans q)

theorem Criteria.count (h : Criteria Γ n P) (cn : Calc Γ n) (hn : Short Γ.toFrame n) :
    Table Γ (fun x => n x+1) (fun x i => (selected (P x) i).length) := by
  apply cn.scan hn cn.wide (fun _ _ hi => selected_bound.trans hi)
  · exact Calc.const 0
  intro B Δ f p i ci hi last
  apply ((h p ci hi).ite (last.add (.const 1)) last).congr
  intro y
  by_cases ht : P (f y) (i y) <;> simp [selected_step,ht]

theorem Criteria.list (h : Criteria Γ n P) (cn : Calc Γ n) (hn : Short Γ.toFrame n) :
    Seq Γ (fun x => selected (P x) (n x)) := by
  have C := h.count cn hn
  refine ⟨C.get cn (fun _ => Nat.lt_succ_self _),hn.mono (fun _ => selected_bound),?_⟩
  intro B Δ f p j cj _
  apply (cn.scope p).loop (F:=fun y i => item (selected (P (f y)) i) (j y))
    (p.short hn) (p.wide cn.wide) (fun _ _ hi => (selected_lb ..).trans hi)
  · exact (Calc.const 0).congr fun _ => by simp [selected,item]
  intro V Θ g q i ci hi last
  have len := C (p.trans q) ci (fun z => (hi z).trans (Nat.lt_succ_self _))
  have test := (cj.scope q).test len
  apply ((h (p.trans q) ci hi).ite (test.ite ci last) last).congr
  intro z
  by_cases ht : P (f (g z)) (i z) <;>
    simp only [Function.comp_apply,selected_step,ht,↓reduceIte,item_concat]

theorem Criteria.sorted (h : Criteria Γ n P) (cn : Calc Γ n) (hn : Short Γ.toFrame n) :
    Seq Γ (fun x => ((Finset.range (n x)).filter (P x)).sort (· ≤ ·)) :=
  (h.list cn hn).congr fun _ => (selected_sort ..).symm

end BSV2.RAM.Gen
