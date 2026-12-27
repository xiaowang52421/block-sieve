import BSV2.GenMarksSequence

/-! Accumulate at most two per letter using a bounded natural register. The integer window sum is recovered by removing the shift. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Grid.Clock Grid.Clock.Mirror Sync Tensor SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {m n : A → ℕ} {J : A → Type} {D : Book Γ J}
  {i : ∀ x, J x} {M : ∀ x, Match (J x)}

variable {w : A → ℕ → ℤ} {a r j l : A → ℕ} {neg : A → Bool}

def window (w : ℕ → ℤ) (a r : ℕ) := ∑ i ∈ range r, mark (w (a+i))

theorem Marks.window_eq (h : Marks Γ m w) (x : A) {a r : ℕ} (hr : a+r≤m x) :
    (window (w x) a r:ℤ) = windowSum (w x) a r+r := by
  unfold window windowSum
  rw [Nat.cast_sum]
  calc
    _ = ∑ i ∈ range r, (w x (a+i)+1) :=
      sum_congr rfl fun i hi => mark_cast (h.unit x _ (by have := mem_range.mp hi; omega)).1
    _ = _ := by rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]

theorem Marks.window_run (h : Marks Γ m w) (ca : Calc Γ a) (cr : Calc Γ r)
    (hr : ∀ x, a x+r x≤m x) :
    Calc Γ (fun x => window (w x) (a x) (r x)) := by
  apply cr.loop (F:=fun x i => window (w x) (a x) i)
    (h.small.mono (fun x => by have := hr x; omega)) (cr.wide.mul (.const 2))
  · intro x k hk
    exact (sum_le_card_nsmul (range k) (fun i => mark (w x (a x+i))) 2 (fun i hi => mark_bound
      (h.unit x _ (by have := hr x; have := mem_range.mp hi; omega)).2)).trans
      (by rw [card_range,smul_eq_mul];exact Nat.mul_le_mul_right _ hk)
  · exact (Calc.const 0).congr fun _ => by simp [window]
  intro B Δ f t i ci hi last
  have q := (h.words.scope t).get ((ca.scope t).add ci) (fun y => by
    have := hr (f y)
    have := hi y
    omega)
  exact (last.add q).congr fun _ => (sum_range_succ ..).symm

end BSV2.RAM.Gen
