import BSV2.AppendixShortScan

/-! Loops with dependent invariants and access to a suffix of a word.
The index of its first letter is k-n when the suffix length is n. -/
namespace BSV2.Appendix.Gen.Emit
variable {X : Type} {Γ : Frame X} {A : X → Type} {m k n : X → ℕ}
  {e : ∀ x, A x ≃ Fin (m x)}

theorem Brief.steps (hk : Brief Γ k) (v : ∀ x i, i ≤ k x → ℕ)
    {u : X → ℕ} (hu : Wide Γ u) (h : ∀ x i hi, v x i hi ≤ u x)
    (hz : Quick Γ (fun x => v x 0 (Nat.zero_le _)))
    (step : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i : Y → ℕ}, Brief Δ i → ∀ (hi : ∀ y, i y < k (f y)),
      Quick Δ (fun y => v (f y) (i y) (hi y).le) →
        Quick Δ (fun y => v (f y) (i y+1) (hi y))) :
    Quick Γ (fun x => v x (k x) le_rfl) := by
  let w := fun x i => v x (min i (k x)) (min_le_right _ _)
  have he (x i) (hi : i ≤ k x) : w x i = v x i hi := by
    dsimp only [w];congr 1;exact min_eq_left hi
  refine (hk.num.fold hk.short w
    ⟨_,hu,fun x i hi => (he x i hi).le.trans (h x i hi)⟩
    (hz.congr (fun x => (he x _ _).symm)) ?_).congr (fun x => he x _ le_rfl)
  intro Y Δ f p i hi hlt hv
  have hi' : Brief Δ i := ⟨hi,(p.short hk.short).mono (fun y => (hlt y).le)⟩
  exact (step p hi' hlt (hv.congr (fun y => he _ _ (hlt y).le))).congr
    (fun y => (he _ _ (hlt y)).symm)

theorem wide_pow_le (hw : Wide Γ (fun x => m x^k x)) (hn : ∀ x, n x ≤ k x) :
    Wide Γ (fun x => m x^n x) := by
  refine ((Bound.const 1).max hw).mono (fun x => ?_)
  by_cases ht : 0 < m x
  · exact (Nat.pow_le_pow_right ht (hn x)).trans (le_max_right _ _)
  · rw [Nat.eq_zero_of_not_pos ht]
    exact (Nat.pow_le_pow_left (by decide : 0 ≤ 1) _).trans
      ((one_pow _).le.trans (le_max_left _ _))

theorem Quick.power (hm : Quick Γ m) (hk : Brief Γ k)
    (hw : Wide Γ (fun x => m x^k x)) : Quick Γ (fun x => m x^k x) :=
  hm.pow hk.num hk.short hw

def suffix {I : Type} {k n : ℕ} (x : Columns k I) (h : n ≤ k) : Columns n I :=
  fun j => x ⟨k-n+j.val,by omega⟩

theorem suffix_all {I : Type} {k : ℕ} (x : Columns k I) :
    suffix x le_rfl = x := by funext i; simp [suffix]

theorem suffix_tail {I : Type} {k n : ℕ} (x : Columns k I) (h : n<k) :
    Fin.tail (suffix x (show n+1≤k from h)) = suffix x h.le := by
  funext i
  apply congrArg x
  exact Fin.ext (by simp only [Fin.val_succ];omega)

variable {x : ∀ i, Columns (k i) (A i)}

theorem Coded.suffix (hx : Coded Γ (fun i => wordCode (e i) (k i)) x) (hk : Brief Γ k)
    (hm : Quick Γ m) (hw : Wide Γ (fun i => m i^k i)) (hn : Brief Γ n)
    (h : ∀ i, n i ≤ k i) :
    Coded Γ (fun i => wordCode (e i) (n i)) (fun i => Emit.suffix (x i) (h i)) := by
  refine Coded.word hn hm (wide_pow_le hw h) _ ?_
  intro Y Δ f p j hj
  exact (Coded.scope hx p).letter (hk.scope p) (hm.scope p)
    (i:=fun y => ⟨k (f y)-n (f y)+(j y).val,by have := h (f y); have := (j y).isLt;omega⟩)
    (((hk.num.sub hn.num).scope p).add hj)

end BSV2.Appendix.Gen.Emit
