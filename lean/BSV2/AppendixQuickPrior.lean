import BSV2.AppendixQuickMass

/-! Weighted lexicographic prefix counts in a polynomial number of
mask-length operations. No loop iterates over the 2^t masks. -/
namespace BSV2.Appendix.Gen.Emit
variable {n i : ℕ}

def prefixValue (w : ℕ → ℕ) (a : Mask n) (i : ℕ) (hi : i ≤ n) :=
  prior w (rank a (n-i)) (suffix a hi)

theorem prefixBound {w : ℕ → ℕ} {a : Mask n} (h : i ≤ n) {u : ℕ}
    (hu : ∀ j ≤ n, w j ≤ u) :
    prefixValue w a i h ≤ 2^n*u := by
  have he := rank_le a (n-i)
  exact (prior_le ..).trans ((mass_le (fun j hj => hu j (by omega))).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) h)))

theorem prefixStep (w : ℕ → ℕ) (a : Mask n) (h : i < n) :
    prefixValue w a (i+1) h =
      (if (a ⟨n-(i+1),by omega⟩).val=1 then mass w i (rank a (n-(i+1))) else 0)
        + prefixValue w a i h.le := by
  let j : Fin n := ⟨n-(i+1),by omega⟩
  have hr : rank a (n-i) = rank a (n-(i+1))+(a j).val := by
    conv => lhs;rw [show n-i=j.val+1 by unfold j;dsimp;omega]
    exact rank_next a j
  rw [prefixValue,prior_step,suffix_tail _ h,prefixValue,hr]
  rfl

variable {X : Type} {Γ : Frame X} {w : X → ℕ → ℕ} {t : X → ℕ}

theorem Weights.prior (h : Weights Γ t w) (ht : Brief Γ t)
    (hw : Wide Γ (fun x => 2^t x)) {a : ∀ x, Mask (t x)}
    (ha : Coded Γ (fun x => binary (t x)) a) :
    Quick Γ (fun x => Emit.prior (w x) 0 (a x)) := by
  obtain ⟨u,hu,hs⟩ := h.bounded ht
  refine (ht.steps (fun x => prefixValue (w x) (a x)) (hw.mul hu)
    (fun x _ hi => prefixBound hi (hs x))
    ((Quick.const 0).congr (fun _ => (prior_zero ..).symm)) ?_).congr ?_
  · intro Y Δ f p i hi he hv
    have hb := (ht.scope p).sub (hi.num.add (.const 1))
    let j := fun y => (⟨t (f y)-(i y+1),by have := he y;omega⟩ : Fin (t (f y)))
    have hl := Coded.letter (u:=fun y => a (f y)) (e:=fun _ => Equiv.refl _)
      (ha.scope p) (ht.scope p) (.const 2) (i:=j) hb.num
    have hr := (ha.scope p).rank (ht.scope p) hb.num
    have hm := (h.scope p).mass (ht.scope p) hi hr
      (wide_pow_le (p.wide hw) (fun y => (he y).le)) (fun y => by
        have := rank_le (a (f y)) (t (f y)-(i y+1))
        have := he y
        omega)
    exact (((hl.num.equal (.const 1)).choose hm (.const 0)).add hv).congr
      (fun y => (prefixStep _ _ (he y)).symm)
  · intro x
    simp only [prefixValue,Nat.sub_self,rank_zero,suffix_all]

theorem Weights.start (h : Weights Γ t w) (ht : Brief Γ t)
    (hw : Wide Γ (fun x => 2^t x)) {i : ∀ x, Fin (2^t x)}
    (hi : Quick Γ (fun x => (i x).val)) :
    Quick Γ (fun x => DAG.start (weight (w x) (t x)) (i x)) :=
  (h.prior ht hw (Coded.support (i:=i) hi)).congr (fun _ => (start_mask ..).symm)

end BSV2.Appendix.Gen.Emit
