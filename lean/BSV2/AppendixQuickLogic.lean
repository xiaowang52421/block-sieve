import BSV2.AppendixQuickFold

/-! Branches and bounded verification of predicates on a quick query. -/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {a b k : X → ℕ} {P Q : X → Prop}

def Test (Γ : Frame X) (P : X → Prop) := Quick Γ (fun x => bit (P x))

theorem Quick.equal (h : Quick Γ a) (k : Quick Γ b) : Test Γ (fun x => a x=b x) :=
  (h.eq k).congr fun _ => by simp [bit]

theorem Quick.less (h : Quick Γ a) (k : Quick Γ b) : Test Γ (fun x => a x < b x) :=
  (h.lt k).congr fun _ => by simp [bit]

namespace Test

theorem scope (h : Test Γ P) (p : View Γ Δ f) : Test Δ (fun y => P (f y)) :=
  Quick.scope (a:=fun x => bit (P x)) h p

theorem congr (h : Test Γ P) (he : ∀ x, P x ↔ Q x) : Test Γ Q :=
  Quick.congr h (fun x => congrArg bit (propext (he x)))

theorem constant (T : Prop) : Test Γ (fun _ => T) := Quick.const _

theorem not (h : Test Γ P) : Test Γ (fun x => ¬ P x) := by
  refine (Quick.equal h (Quick.const 0)).congr ?_
  intro x
  by_cases hx : P x <;> simp [hx]

theorem and (h : Test Γ P) (k : Test Γ Q) : Test Γ (fun x => P x ∧ Q x) := by
  refine (Quick.mul h k).congr ?_
  intro x
  by_cases hx : P x <;> simp [hx]

theorem or (h : Test Γ P) (k : Test Γ Q) : Test Γ (fun x => P x ∨ Q x) :=
  (h.not.and k.not).not.congr (fun _ => by tauto)

theorem imp (h : Test Γ P) (k : Test Γ Q) : Test Γ (fun x => P x → Q x) :=
  (h.not.or k).congr (fun _ => by tauto)

theorem casesOn (h : Test Γ P)
    (yes : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      (∀ y, P (f y)) → Quick Δ (fun y => a (f y)))
    (no : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      (∀ y, ¬ P (f y)) → Quick Δ (fun y => a (f y))) : Quick Γ a := by
  refine (Quick.branch (b:=a) (d:=a) h ?_ ?_).congr (fun _ => by simp)
  · exact fun p hh => yes p (fun y => by_contra fun hn => hh y (bit_no hn))
  · exact fun p hh => no p (fun y hy => by simpa [hy] using hh y)

theorem verify (h : Test Γ P)
    (yes : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      (∀ y, P (f y)) → Test Δ (fun y => Q (f y)))
    (no : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      (∀ y, ¬ P (f y)) → Test Δ (fun y => Q (f y))) : Test Γ Q :=
  h.casesOn (a:=fun x => bit (Q x)) (fun p hp => yes p hp) (fun p hp => no p hp)

theorem choose [DecidablePred P] (h : Test Γ P) (ha : Quick Γ a) (hb : Quick Γ b) :
    Quick Γ (fun x => if P x then a x else b x) := by
  apply h.casesOn
  · exact fun p hh => (ha.scope p).congr (fun y => by rw [ite_eq_left (hh y)])
  · exact fun p hh => (hb.scope p).congr (fun y => by rw [ite_eq_right (hh y)])

theorem all (hk : Quick Γ k) (hl : Short Γ k) (T : X → ℕ → Prop)
    (hs : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i : Y → ℕ}, Quick Δ i → (∀ y, i y < k (f y)) → Test Δ (fun y => T (f y) (i y))) :
    Test Γ (fun x => ∀ i < k x, T x i) := by
  refine hk.fold hl (fun x n => bit (∀ i < n, T x i))
    ⟨_,.const 1,fun _ _ _ => by dsimp only [bit];split <;> decide⟩
    (Quick.congr (.const 1) (fun _ => by simp)) ?_
  intro Y Δ f p i hi he hv
  exact (Test.and (P:=fun y => ∀ j < i y, T (f y) j) hv (hs p hi he)).congr
    (fun _ => (Nat.forall_lt_succ_right ..).symm)

theorem allFin (hk : Quick Γ k) (hl : Short Γ k) (T : ∀ x, Fin (k x) → Prop)
    (hs : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i : ∀ y, Fin (k (f y))}, Quick Δ (fun y => (i y).val) →
      Test Δ (fun y => T (f y) (i y))) :
    Test Γ (fun x => ∀ i, T x i) := by
  refine (all hk hl (fun x i => ∀ h : i < k x, T x ⟨i,h⟩) ?_).congr ?_
  · intro Y Δ f p i hi he
    exact (hs p (i:=fun y => ⟨i y,he y⟩) hi).congr (fun y =>
      ⟨fun h _ => h,fun h => h (he y)⟩)
  · exact fun x => ⟨fun h i => h i i.isLt i.isLt,fun h _ _ _ => h _⟩

end Test

theorem Quick.le (h : Quick Γ a) (k : Quick Γ b) : Test Γ (fun x => a x ≤ b x) :=
  (k.less h).not.congr (fun _ => not_lt)

end BSV2.Appendix.Gen.Emit
