import BSV2.DirectoryBasic

/-! Variable-cost simulation of a directory-backed command loop. -/
namespace BSV2.RAM.Directory
open Trace

namespace TraceParts
variable {α β : Type} {a : Trace α} {f : α → Trace β} {B k : ℕ} {v : β}

theorem left (h : Good B k v (a.bind f)) : Good B a.ticks a.out a :=
  ⟨rfl, le_rfl, (le_max_left _ _).trans h.2.2.1,
    (show a.valid = true ∧ (f a.out).valid = true from (by simpa only [Trace.bind, Bool.and_eq_true] using h.2.2.2)).1⟩

theorem right (h : Good B k v (a.bind f)) :
    Good B (f a.out).ticks v (f a.out) :=
  ⟨h.1, le_rfl, (le_max_right _ _).trans h.2.2.1,
    (show a.valid = true ∧ (f a.out).valid = true from (by simpa only [Trace.bind, Bool.and_eq_true] using h.2.2.2)).2⟩

theorem ticks (h : Good B k v (a.bind f)) : a.ticks + (f a.out).ticks ≤ k := h.2.1
end TraceParts

theorem fee_pos (w : ℕ) : 0 < fee w := by
  unfold fee
  positivity

/-- The two loops may have different costs on different iterations. The
    bound uses the actual source trace for the entire prefix. -/
theorem loop_sim
    {B w t T P : ℕ} {z : Mem}
    (f g : ℕ → Mem → Trace Mem)
    (hs : ∀ (i n : ℕ) (v m : Mem), State B w t n z v m →
      (hn : n + (f i v).ticks ≤ T) →
      Good B (f i v).ticks (f i v).out (f i v) →
      ∃ n' m', n' ≤ n + (f i v).ticks ∧
        Good P ((f i v).ticks * fee w) m' (g i m) ∧
        State B w t n' z (f i v).out m')
    (l : ℕ) (hl : l ≤ P) {n K : ℕ} {v m : Mem}
    (hn : n + K ≤ T) (h : State B w t n z v m)
    (hf : Good B K (loop f v l).out (loop f v l)) :
    ∃ n' m', n' ≤ n + (loop f v l).ticks ∧
      Good P ((loop f v l).ticks * fee w) m' (loop g m l) ∧
      State B w t n' z (loop f v l).out m' := by
  induction l with
  | zero =>
    refine ⟨n, m, ?_, ?_, h⟩
    · exact Nat.le_add_right ..
    · exact (good_pay m (Nat.zero_le P) 2).mono (by
        change 2 ≤ 2 * fee w
        have := fee_pos w
        omega)
  | succ l ih =>
    change Good B K _
      ((loop f v l).bind fun a => (f l a).bind fun b => pay b 3 (l+1)) at hf
    have hp := TraceParts.left hf
    have hr := TraceParts.right hf
    have hb := TraceParts.left hr
    have ht := TraceParts.ticks hf
    have ht' : (loop f v l).ticks + (f l (loop f v l).out).ticks + 3 ≤ K := ht
    obtain ⟨n₁,m₁,hn₁,hm₁,hs₁⟩ := ih (by omega) (hp.mono (by omega))
    obtain ⟨n₂,m₂,hn₂,hm₂,hs₂⟩ := hs l n₁ _ _ hs₁ (by omega) hb
    refine ⟨n₂,m₂,?_,?_,?_⟩
    · change n₂ ≤ n + ((loop f v l).ticks +
        ((f l (loop f v l).out).ticks + 3))
      omega
    · change Good P _ _ ((loop g m l).bind fun a =>
          (g l a).bind fun b => pay b 3 (l+1))
      apply Good.mono (hm₁.bind (hm₂.bind (good_pay m₂ (show l+1 ≤ P by omega) 3)))
      change (loop f v l).ticks * fee w +
          ((f l (loop f v l).out).ticks * fee w + 3) ≤
        ((loop f v l).ticks + ((f l (loop f v l).out).ticks + 3)) * fee w
      rw [Nat.add_mul, Nat.add_mul]
      have := fee_pos w
      omega
    · exact hs₂
end BSV2.RAM.Directory


