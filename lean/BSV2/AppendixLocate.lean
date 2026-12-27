import BSV2.AppendixQuickPrior

/-! Binary recovery from monotone threshold queries. Empty blocks
require no special case because the containing block has a witness
offset strictly below its own size. -/
namespace BSV2.Appendix.Gen.Emit
variable {n i : ℕ}

def topBits (a b : ℕ) := a - a%(2^b)

theorem topBits_step (a j : ℕ) :
    (if topBits a (j+1)+2^j ≤ a then topBits a (j+1)+2^j else topBits a (j+1)) =
      topBits a j := by
  have hv : 0 < 2^j := pow_pos (by decide) _
  have hh := Nat.mod_lt a (show 0 < 2*2^j by omega)
  have he := Nat.mod_le a (2*2^j)
  have hm := Nat.mod_mod_of_dvd a (Nat.dvd_mul_left (2^j) 2)
  unfold topBits
  rw [pow_succ']
  by_cases h : a%(2*2^j) < 2^j
  · rw [Nat.mod_eq_of_lt h] at hm
    rw [ite_eq_right (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (le_of_not_gt h),
      Nat.mod_eq_of_lt (show a%(2*2^j)-2^j < 2^j by omega)] at hm
    rw [ite_eq_left (by omega)]
    omega

variable {X : Type} {Γ : Frame X} {t a : X → ℕ} {w : X → ℕ → ℕ}

theorem Brief.locate (ht : Brief Γ t) (hw : Wide Γ (fun x => 2^t x))
    (ha : ∀ x, a x < 2^t x)
    (test : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {j : ∀ y, Fin (2^t (f y))}, Quick Δ (fun y => (j y).val) →
        Test Δ (fun y => (j y).val ≤ a (f y))) :
    Quick Γ a := by
  let v := fun x i => topBits (a x) (t x-i)
  have hn := (Quick.const 2).power ht hw
  refine (ht.num.fold ht.short v ⟨_,hw, fun x _ _ => (Nat.sub_le _ _).trans (ha x).le⟩
    ((Quick.const 0).congr (fun x => by simp [v,topBits,Nat.mod_eq_of_lt (ha x)])) ?_).congr ?_
  · intro Y Δ f p i hi he hv
    have hk := (ht.scope p).sub (hi.add (.const 1))
    have hb := (Quick.const 2).power hk
      (wide_pow_le (p.wide hw) (fun _ => Nat.sub_le ..))
    let b := fun y => v (f y) (i y)+2^(t (f y)-(i y+1))
    have hc : Quick Δ b := hv.add hb
    have hp : Test Δ (fun y => b y ≤ a (f y)) := by
      apply (hc.less (hn.scope p)).verify
      · intro Z Ξ g q h
        exact test (p.trans q) (j:=fun z => ⟨b (g z),h z⟩) (hc.scope q)
      · intro Z Ξ g q h
        exact (Test.constant False).congr (fun z => by
          exact iff_of_false id (fun he => h z (he.trans_lt (ha _))))
    refine (hp.choose hc hv).congr ?_
    intro y
    dsimp only [b,v]
    simp only [show t (f y)-i y=t (f y)-(i y+1)+1 by have := he y;omega]
    exact topBits_step ..
  · exact fun _ => by simp [v,topBits,Nat.mod_one]

theorem Weights.locate (h : Weights Γ t w) (ht : Brief Γ t)
    (hw : Wide Γ (fun x => 2^t x))
    {z : ∀ x, Fin (∑ i, weight (w x) (t x) i)}
    (hz : Quick Γ (fun x => (z x).val)) :
    Quick Γ (fun x => ((finSigmaFinEquiv (n:=weight (w x) (t x))).symm (z x)).1.val) := by
  apply ht.locate hw (fun _ => Fin.isLt _)
  intro Y Δ f p j hj
  refine (((h.scope p).start (ht.scope p) (p.wide hw) (i:=j) hj).le (hz.scope p)).congr ?_
  intro y
  obtain ⟨⟨a,i⟩,he⟩ := (finSigmaFinEquiv (n:=weight (w (f y)) (t (f y)))).surjective (z (f y))
  rw [← he,Equiv.symm_apply_apply]
  exact owner ..

end BSV2.Appendix.Gen.Emit
