import BSV2.AppendixJumpValues

/-!
Uniform RAM queries for both product-fibre links. A previous-link query
may recompute the last link of each suffix. The two loops have at most
the word length many iterations each.
-/
namespace BSV2.Appendix.Gen.Emit
variable {X : Type} {Γ : Frame X} {A : X → Type} {m k : X → ℕ}
  {e : ∀ x, A x ≃ Fin (m x)} {g : ∀ x, A x → A x}

theorem wordBound {a m i n : ℕ} (h : i ≤ n) (hl : a < m^i+1) :
    a ≤ max 1 (m^n) := by
  by_cases ht : 0 < m
  · exact (Nat.le_of_lt_succ hl).trans ((Nat.pow_le_pow_right ht h).trans (le_max_right _ _))
  · refine (Nat.le_of_lt_succ hl).trans ?_
    rw [Nat.eq_zero_of_not_pos ht]
    exact (Nat.pow_le_pow_left (by decide : 0 ≤ 1) _).trans
      ((one_pow _).le.trans (le_max_left _ _))

namespace Wire

theorem lastWord (hg : Wire Γ e e g) (hm : Brief Γ m) (j : ∀ x, Jump (e x) (g x))
    (hk : Brief Γ k) (hw : Wide Γ (fun x => m x ^ k x)) :
    Wire Γ (fun x => wordCode (e x) (k x)) (fun x => optCode (wordCode (e x) (k x)))
      (fun x => ((j x).columns (k x)).last) := by
  intro Y Δ f p a ha
  let v := fun y i (hi : i ≤ k (f y)) => lastNum (j (f y)) (suffix (a y) hi)
  have hx := (Bound.const 1).max (p.wide hw)
  have hv (y i hi) : v y i hi ≤ max 1 (m (f y)^k (f y)) :=
    wordBound hi (Fin.isLt _)
  refine ((hk.scope p).steps v hx hv (.const 1) ?_).congr ?_
  · intro Z Ξ h t i hi ht hc
    let b := p.trans t
    have hh := (ha.scope t).letter (hk.scope b) (hm.num.scope b)
      (i:=fun z => ⟨k (f (h z))-(i z+1)+0,by have := ht z;omega⟩)
      (((hk.num.scope b).sub (hi.num.add (.const 1))).add (.const 0))
    have hl := (hg.last hm j) b hh
    have hm' := (hm.num.scope b).power hi
      (wide_pow_le (b.wide hw) (fun z => (ht z).le))
    refine (hm'.linkPair hl.num hc).congr (fun z => ?_)
    have he := lastNum_succ (j (f (h z))) (suffix (a (h z)) (show i z+1 ≤ _ from ht z))
    rw [suffix_tail _ (ht z)] at he
    exact he
  · intro y
    change lastNum _ (suffix _ le_rfl) = _
    rw [suffix_all]
    rfl

theorem prevWord (hg : Wire Γ e e g) (hm : Brief Γ m) (j : ∀ x, Jump (e x) (g x))
    (hk : Brief Γ k) (hw : Wide Γ (fun x => m x ^ k x)) :
    Wire Γ (fun x => wordCode (e x) (k x)) (fun x => optCode (wordCode (e x) (k x)))
      (fun x => ((j x).columns (k x)).prev) := by
  intro Y Δ f p a ha
  let v := fun y i (hi : i ≤ k (f y)) => prevNum (j (f y)) (suffix (a y) hi)
  have hx := (Bound.const 1).max (p.wide hw)
  have hv (y i hi) : v y i hi ≤ max 1 (m (f y)^k (f y)) :=
    wordBound hi (Fin.isLt _)
  refine ((hk.scope p).steps v hx hv (.const 0) ?_).congr ?_
  · intro Z Ξ h t i hi ht hc
    let b := p.trans t
    have hh := (ha.scope t).letter (hk.scope b) (hm.num.scope b)
      (i:=fun z => ⟨k (f (h z))-(i z+1)+0,by have := ht z;omega⟩)
      (((hk.num.scope b).sub (hi.num.add (.const 1))).add (.const 0))
    have hp := (hg.prev hm j) b hh
    have hw' := wide_pow_le (n:=i) (b.wide hw) (fun z => (ht z).le)
    have hm' := (hm.num.scope b).power hi hw'
    have hs := (ha.scope t).suffix (hk.scope b) (hm.num.scope b) (b.wide hw)
      hi (fun z => (ht z).le)
    have hu := ((hg.scope b).columns hi (hm.num.scope b) (hm.num.scope b) hw').atArg hs
    have hl := ((hg.scope b).lastWord (hm.scope b) (fun z => j (f (h z))) hi hw').atArg hu
    refine (hm'.linkPrev hh.num hc hp.num hl.num).congr (fun z => ?_)
    have he := prevNum_succ (j (f (h z))) (suffix (a (h z)) (show i z+1 ≤ _ from ht z))
    rw [suffix_tail _ (ht z)] at he
    exact he
  · intro y
    change prevNum _ (suffix _ le_rfl) = _
    rw [suffix_all]
    rfl

end Wire
end BSV2.Appendix.Gen.Emit
