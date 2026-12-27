import BSV2.AppendixListed

/-! Reading the active mask, deleting passive symbols, and inserting
them again. The rank and select loops agree with the prescribed order
used in the passive DAG. -/
namespace BSV2.Appendix.Gen.Emit
open Kernel
variable {X D : Type} {Γ : Frame X} {t : X → ℕ} {m : ℕ}
  {s : ∀ x, Finset (Fin (t x))} {e : D ≃ Fin m}

def subCode {n : ℕ} (e : D ≃ Fin m) (s : Finset (Fin n)) :=
  (subOrder s D).trans (wordCode e s.card)

theorem card_mask {n : ℕ} (s : Finset (Fin n)) : s.card ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem Selected.spread (hs : Selected Γ s) (ht : Brief Γ t)
    (hw : Wide Γ (fun x => (m+1)^t x)) :
    Wire Γ (fun x => wordCode e (s x).card) (fun x => wordCode (optCode e) (t x))
      (fun x => Kernel.spread (s x) ∘ (subOrder (s x) D).symm) := by
  intro Y Δ f p a ha
  apply Coded.word (ht.scope p) (.const _) (p.wide hw)
  intro Z Ξ g q i hi
  let j := p.trans q
  unfold Coded
  apply ((hs.scope j).member (ht.scope j) (i:=i) hi).casesOn
  · intro U Θ b u he
    dsimp only [Function.comp_apply] at he
    let v := j.trans u
    have hc := (hs.scope v).index (ht.scope v) (i:=fun z => ⟨i (b z),he z⟩) (hi.scope u)
    have h := (Coded.scope ha (q.trans u)).letter ((hs.card ht).scope v) (.const m)
      (i:=fun z => listed (s (f (g (b z)))) ⟨i (b z),he z⟩) hc
    exact h.some.num.congr (fun z => by
      simp only [Function.comp_apply,Kernel.spread,dite_eq_left (he z)];rfl)
  · intro U Θ b u he
    dsimp only [Function.comp_apply] at he
    exact (Quick.const 0).congr (fun z => by
      simp only [Function.comp_apply,Kernel.spread,dite_eq_right (he z)];rfl)

variable {a : ∀ x, Columns (t x) (Option D)}

theorem Coded.mask (ha : Coded Γ (fun x => wordCode (optCode e) (t x)) a)
    (ht : Brief Γ t) (hw : Wide Γ (fun x => 2^t x)) :
    Selected Γ (fun x => Kernel.active (a x)) := by
  refine Coded.word (e:=fun _ => Equiv.refl (Fin 2)) ht (.const 2) hw
    (fun x => littleMask (t x) (Kernel.active (a x))) ?_
  intro Y Δ f p i hi
  have hz := (ha.scope p).letter (ht.scope p) (.const _) (i:=i) hi
  refine (hz.eqNone.choose (.const 0) (.const 1)).congr ?_
  intro y
  cases he : a (f y) (i y) <;> simp [littleMask,Kernel.active,he]

theorem Selected.support {i : ∀ x, Fin (2^t x)} (hi : Quick Γ (fun x => (i x).val)) :
    Selected Γ (fun x => Gen.support (t x) (i x)) := by
  unfold Selected
  refine (Coded.support (i:=i) hi).congr ?_
  intro x
  change _ = littleMask _ ((littleMask _).symm ((binary _).symm (i x)))
  rw [Equiv.apply_symm_apply]

theorem Coded.extract (ha : Coded Γ (fun x => wordCode (optCode e) (t x)) a)
    (ht : Brief Γ t) (hw : Wide Γ (fun x => 2^t x)) (hm : Wide Γ (fun x => m^t x)) :
    Coded Γ (fun x => subCode e (Gen.support (t x) (extractSymbols (a x)).1))
      (fun x => (extractSymbols (a x)).2) := by
  let s := fun x => Gen.support (t x) (extractSymbols (a x)).1
  have hs : Selected Γ s := Selected.support (i:=fun x => (extractSymbols (a x)).1)
    (ha.mask ht hw).bits.num
  have hn := hs.card ht
  let y := fun x => subOrder (s x) D (extractSymbols (a x)).2
  refine Coded.word (e:=fun _ => e) hn (.const m)
    (wide_pow_le hm (fun _ => card_mask _)) y ?_
  intro Y Δ f p i hi
  let j := fun z => (listed (s (f z))).symm (i z)
  have hj := (hs.scope p).position (ht.scope p) (j:=i) hi
  have hu := (ha.scope p).letter (ht.scope p) (.const _) (i:=fun z => (j z).val) hj
  have he (z : Y) : a (f z) (j z).val = Option.some (y (f z) (i z)) := by
    have hh := congrFun (extract_ok (a (f z))) (j z).val
    rw [Kernel.spread,dite_eq_left (j z).property] at hh
    exact hh.symm
  exact (hu.num.sub (.const 1)).congr (fun z => by rw [he];rfl)

end BSV2.Appendix.Gen.Emit
