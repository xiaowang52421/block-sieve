import BSV2.AppendixWordCode

/-! Computing maxima in short one-letter alphabets. The result is
the option code, including zero for an empty fibre. -/
namespace BSV2.Appendix.Gen.Emit
variable {I : Type} {n k : ℕ} {s : I ≃ Fin n}

open Classical in
noncomputable def high (P : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | i+1 => if P i then i+1 else high P i

theorem high_le (P : ℕ → Prop) (k : ℕ) : high P k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [high];split <;> omega

theorem high_iff (P : ℕ → Prop) (k a : ℕ) :
    high P k ≤ a ↔ ∀ i < k, P i → i < a := by
  induction k with
  | zero => simp [high]
  | succ k ih =>
    rw [high,Nat.forall_lt_succ_right]
    split
    · next h =>
      exact ⟨fun ha => ⟨fun i hi _ => by omega,fun _ => ha⟩,fun hh => hh.2 h⟩
    · next h => simp only [h,false_implies,and_true,ih]

theorem high_top (P : I → Prop) {o : Option I} (h : Top s P o) :
    high (fun i => ∀ h : i<n, P (s.symm ⟨i,h⟩)) n = (optCode s o).val := by
  let T := fun i => ∀ h : i<n, P (s.symm ⟨i,h⟩)
  cases o with
  | none =>
    apply Nat.eq_zero_of_le_zero
    apply (high_iff _ _ _).mpr
    exact fun i hi hh => (h _ (hh hi)).elim
  | some a =>
    change high T n = (s a).val+1
    apply le_antisymm
    · refine (high_iff T _ _).mpr (fun i hi hh => Nat.lt_succ_of_le ?_)
      simpa only [Equiv.apply_symm_apply] using h.2 _ (hh hi)
    · exact (high_iff T _ _).mp le_rfl _ (s a).isLt
        (fun _ => by simpa only [Fin.eta,Equiv.symm_apply_apply] using h.1)

variable {X : Type} {Γ : Frame X} {A B : X → Type} {m v : X → ℕ}
  {e : ∀ x, A x ≃ Fin (m x)} {d : ∀ x, B x ≃ Fin (v x)}

theorem Coded.top (hm : Brief Γ m) (P : ∀ x, A x → Prop) {o : ∀ x, Option (A x)}
    (ho : ∀ x, Top (e x) (P x) (o x))
    (test : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i : ∀ y, A (f y)}, Coded Δ (fun y => e (f y)) i →
        Test Δ (fun y => P (f y) (i y))) :
    Coded Γ (fun x => optCode (e x)) o := by
  let T := fun x i => ∀ h : i < m x, P x ((e x).symm ⟨i,h⟩)
  refine (hm.num.fold hm.short (fun x i => high (T x) i)
    ⟨_,hm.num.wide,fun _ _ h => (high_le ..).trans h⟩ (.const 0) ?_).congr
    (fun x => high_top _ (ho x))
  intro Y Δ f p i hi he hv
  have ht : Test Δ (fun y => T (f y) (i y)) :=
    (test p (i:=fun y => (e (f y)).symm ⟨i y,he y⟩)
      (hi.congr (fun _ => by rw [Equiv.apply_symm_apply]))).congr
        (fun y => ⟨fun h _ => h,fun h => h (he y)⟩)
  classical
  exact (ht.choose (hi.add (.const 1)) hv).congr (fun y => by by_cases h : T (f y) (i y) <;> simp [high,h])

theorem Coded.getD {o : ∀ x, Option (A x)} {z : ∀ x, A x}
    (ho : Coded Γ (fun x => optCode (e x)) o) (hz : Coded Γ e z) :
    Coded Γ e (fun x => (o x).getD (z x)) := by
  unfold Coded
  apply ho.splitOpt
  · exact fun p h => (hz.num.scope p).congr (fun _ => by simp only [h,Option.getD_none])
  · exact fun _ _ hi h => hi.num.congr (fun _ => by simp only [h,Option.getD_some])

namespace Wire
variable {g : ∀ x, A x → B x} {j : ∀ x, Jump (e x) (g x)}

theorem prev (hg : Wire Γ e d g) (hm : Brief Γ m) (j : ∀ x, Jump (e x) (g x)) :
    Wire Γ e (fun x => optCode (e x)) (fun x => (j x).prev) := by
  intro Y Δ f p i hi
  apply Coded.top (hm.scope p)
    (fun y a => g (f y) a = g (f y) (i y) ∧ (e (f y) a).val < (e (f y) (i y)).val)
    (fun y => (j (f y)).prev_spec _)
  intro Z Ξ b t a ha
  exact ((hg (p.trans t) ha).equal ((hg p hi).scope t)).and
    (ha.num.less (hi.num.scope t))

theorem last (hg : Wire Γ e d g) (hm : Brief Γ m) (j : ∀ x, Jump (e x) (g x)) :
    Wire Γ d (fun x => optCode (e x)) (fun x => (j x).last) := by
  intro Y Δ f p i hi
  apply Coded.top (hm.scope p) (fun y a => g (f y) a = i y)
    (fun y => (j (f y)).last_spec _)
  exact fun t _ ha => (hg (p.trans t) ha).equal (hi.scope t)

end Wire
end BSV2.Appendix.Gen.Emit
