import BSV2.AppendixMaskRank

/-! Binomial sums are computed multiplicatively. The accumulator for
a binomial coefficient is bounded by 2^n, without forming n!. -/
namespace BSV2.Appendix.Gen.Emit
open Finset
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {w : X → ℕ → ℕ} {k t n b : X → ℕ}

theorem Brief.choose (hn : Brief Γ n) (hk : Brief Γ k)
    (hw : Wide Γ (fun x => 2^n x)) : Quick Γ (fun x => (n x).choose (k x)) := by
  refine hk.num.fold hk.short (fun x i => (n x).choose i)
    ⟨_,hw,fun _ _ _ => Nat.choose_le_two_pow ..⟩ ((Quick.const 1).congr (by simp)) ?_
  intro Y Δ f p i hi _ hv
  refine ((hv.mul ((hn.num.scope p).sub hi)).div (hi.add (.const 1))).congr ?_
  intro y
  rw [← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]

def Weights (Γ : Frame X) (t : X → ℕ) (w : X → ℕ → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, View Γ Δ f →
    ∀ ⦃i : Y → ℕ⦄, Brief Δ i → (∀ y, i y ≤ t (f y)) →
      Quick Δ (fun y => w (f y) (i y))

namespace Weights

theorem scope (h : Weights Γ t w) (p : View Γ Δ f) :
    Weights Δ (fun y => t (f y)) (fun y => w (f y)) := fun _ _ _ q => h (p.trans q)

theorem bounded (h : Weights Γ t w) (ht : Brief Γ t) :
    ∃ u, Wide Γ u ∧ ∀ x i, i ≤ t x → w x i ≤ u x := by
  let Y := {a : X × ℕ // a.2 ≤ t a.1}
  let g := fun y : Y => y.val.1
  let i := fun y : Y => y.val.2
  let p := (Γ.restrict g).trans ((Γ.pull g).extend i)
  have hi : Brief ((Γ.pull g).push i) i :=
    ⟨Quick.reg 0 ((p.wide ht.num.wide).mono (fun y => y.property)),
      (p.short ht.short).mono (fun y => y.property)⟩
  obtain ⟨d,hd⟩ := (h p hi (fun y => y.property)).wide
  exact ⟨_,Γ.words.bound d,fun x j hj => hd ⟨(x,j),hj⟩⟩

theorem mass (h : Weights Γ t w) (ht : Brief Γ t) (hn : Brief Γ n) (hb : Brief Γ b)
    (hw : Wide Γ (fun x => 2^n x)) (he : ∀ x, b x+n x ≤ t x) :
    Quick Γ (fun x => Emit.mass (w x) (n x) (b x)) := by
  obtain ⟨u,hu,hs⟩ := h.bounded ht
  let g := fun x i => (n x).choose i * w x (b x+i)
  have hsum : Wide Γ (fun x => ∑ i ∈ range (n x+1), g x i) := by
    refine (hw.mul hu).mono (fun x => ?_)
    unfold g
    rw [← mass_eq]
    exact mass_le (fun i hi => hs x i (hi.trans (he x)))
  refine ((hn.num.add (.const 1)).sum (hn.short.add (.const 1)) g hsum ?_).congr
    (fun _ => (mass_eq ..).symm)
  intro Y Δ f p i hi hlt
  have hh : Brief Δ i :=
    ⟨hi,(p.short hn.short).mono (fun y => Nat.le_of_lt_succ (hlt y))⟩
  exact ((hn.scope p).choose hh (p.wide hw)).mul (h p ((hb.scope p).add hh)
    (fun y => (Nat.add_le_add_left (Nat.le_of_lt_succ (hlt y)) _).trans (he _)))

end Weights
end BSV2.Appendix.Gen.Emit
