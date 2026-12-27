import BSV2.AppendixJump

/-! Tensor-product scatter addresses. The base table is a finite scan on
one letter. There is no search over whole words when f increases. -/
namespace BSV2.Appendix.Gen
variable {X Y Z W : Type} {n m : ℕ} {s : X ≃ Fin n} {t : X → Y}

theorem Top.convert {P : X → Prop} {p : Option X} (h : Top s P p)
    (e : Z ≃ X) (hm : n=m) {Q : Z → Prop} (he : ∀ z, Q z ↔ P (e z)) :
    Top ((e.trans s).trans (finCongr hm)) Q (p.map e.symm) := by
  subst m
  cases p with
  | none => exact fun z hz => h (e z) ((he z).mp hz)
  | some x =>
    refine ⟨(he _).mpr (by rw [Equiv.apply_symm_apply];exact h.1),fun z hz => ?_⟩
    change (s (e z)).val ≤ (s (e (e.symm x))).val
    rw [Equiv.apply_symm_apply]
    exact h.2 _ ((he _).mp hz)

def Jump.convert (a : Jump s t) (e : Z ≃ X) (b : W ≃ Y) (hm : n=m)
    (u : Z → W) (he : ∀ z, b (u z)=t (e z)) :
    Jump ((e.trans s).trans (finCongr hm)) u where
  prev z := (a.prev (e z)).map e.symm
  last w := (a.last (b w)).map e.symm
  prev_spec z := (a.prev_spec (e z)).convert e hm (by
    intro i
    rw [← he,← he,b.injective.eq_iff]
    rfl)
  last_spec w := (a.last_spec (b w)).convert e hm (by
    intro i
    rw [← he,b.injective.eq_iff])

def noLetters (X : Type) (n : ℕ) : Columns 0 X ≃ Fin (n^0) where
  toFun _ := ⟨0,by simp⟩
  invFun _ := Fin.elim0
  left_inv _ := Subsingleton.elim ..
  right_inv i := Fin.ext (by have h : i.val < 1 := i.isLt;dsimp only;omega)

def wordCode (s : X ≃ Fin n) : (f : ℕ) → Columns f X ≃ Fin (n^f)
  | 0 => noLetters X n
  | f+1 =>
    ((Fin.consEquiv (fun _ : Fin (f+1) => X)).symm.trans
      (prodCode s (wordCode s f))).trans (finCongr (pow_succ' n f).symm)

def pointwise (t : X → Y) (f : ℕ) (x : Columns f X) : Columns f Y := t ∘ x

def Jump.columns (a : Jump s t) : (f : ℕ) → Jump (wordCode s f) (pointwise t f)
  | 0 => ⟨fun _ => none,fun _ => some Fin.elim0,
      fun _ _ hi => Nat.lt_irrefl _ (show 0<0 from hi.2),
      fun _ => ⟨Subsingleton.elim ..,fun _ _ => le_rfl⟩⟩
  | f+1 =>
    (a.prod (a.columns f)).convert (Fin.consEquiv (fun _ : Fin (f+1) => X)).symm
      (Fin.consEquiv (fun _ : Fin (f+1) => Y)).symm
      (pow_succ' n f).symm (pointwise t (f+1)) (fun _ => rfl)

end BSV2.Appendix.Gen
