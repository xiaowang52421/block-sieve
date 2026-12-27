import BSV2.AppendixDefinableFold

/-! Boolean verification lemmas. Classical propositions occur only in
the specification. The witness extracted by Can.realize is arithmetic
syntax with no proposition or decision procedure at runtime. -/
namespace BSV2.Appendix.Gen
open RAM
variable {X Y : Type} {s : X → Mem} {r : Y → Mem} {f : Y → X}
  {a b k : X → ℕ} {P Q : X → Prop}

open Classical in
noncomputable def bit (P : Prop) : ℕ := if P then 1 else 0

@[simp] theorem bit_yes {P : Prop} (h : P) : bit P=1 := by simp [bit,h]
@[simp] theorem bit_no {P : Prop} (h : ¬ P) : bit P=0 := by simp [bit,h]

def Check (s : X → Mem) (P : X → Prop) := Can s (fun x => bit (P x))

theorem Can.equal (h : Can s a) (k : Can s b) : Check s (fun x => a x=b x) :=
  (h.eq k).congr fun _ => by simp [bit]

theorem Can.less (h : Can s a) (k : Can s b) : Check s (fun x => a x < b x) :=
  (h.lt k).congr fun _ => by simp [bit]

namespace Check

theorem scope (h : Check s P) (p : Access s r f) : Check r (fun y => P (f y)) :=
  Can.scope (a:=fun x => bit (P x)) h p

theorem congr (h : Check s P) (he : ∀ x, P x ↔ Q x) : Check s Q :=
  Can.congr h (fun x => congrArg bit (propext (he x)))

theorem constant (T : Prop) : Check s (fun _ => T) := Can.const _

theorem not (h : Check s P) : Check s (fun x => ¬ P x) := by
  refine (Can.equal h (Can.const 0)).congr ?_
  intro x
  by_cases hx : P x <;> simp [hx]

theorem and (h : Check s P) (k : Check s Q) : Check s (fun x => P x ∧ Q x) := by
  refine (Can.mul h k).congr ?_
  intro x
  by_cases hx : P x <;> simp [hx]

theorem or (h : Check s P) (k : Check s Q) : Check s (fun x => P x ∨ Q x) :=
  (h.not.and k.not).not.congr (fun _ => by tauto)

theorem imp (h : Check s P) (k : Check s Q) : Check s (fun x => P x → Q x) :=
  (h.not.or k).congr (fun _ => by tauto)

theorem casesOn (h : Check s P)
    (yes : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      (∀ y, P (f y)) → Can r (fun y => a (f y)))
    (no : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      (∀ y, ¬ P (f y)) → Can r (fun y => a (f y))) : Can s a := by
  refine (Can.branch (b:=a) (d:=a) h ?_ ?_).congr (fun _ => by simp)
  · exact fun p hh => yes p (fun y => by_contra fun hn => hh y (bit_no hn))
  · exact fun p hh => no p (fun y hy => by simpa [hy] using hh y)

theorem verify (h : Check s P)
    (yes : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      (∀ y, P (f y)) → Check r (fun y => Q (f y)))
    (no : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      (∀ y, ¬ P (f y)) → Check r (fun y => Q (f y))) : Check s Q :=
  h.casesOn (a:=fun x => bit (Q x)) (fun p hp => yes p hp) (fun p hp => no p hp)

theorem choose [DecidablePred P] (h : Check s P) (ha : Can s a) (hb : Can s b) :
    Can s (fun x => if P x then a x else b x) := by
  apply h.casesOn
  · exact fun p hh => (ha.scope p).congr (fun y => by rw [ite_eq_left (hh y)])
  · exact fun p hh => (hb.scope p).congr (fun y => by rw [ite_eq_right (hh y)])

theorem all (hk : Can s k) (T : X → ℕ → Prop)
    (hs : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      ∀ {i : Y → ℕ}, Can r i → (∀ y, i y < k (f y)) → Check r (fun y => T (f y) (i y))) :
    Check s (fun x => ∀ i < k x, T x i) := by
  refine hk.fold (fun x n => bit (∀ i < n, T x i))
    (Can.congr (.const 1) (fun _ => by simp)) ?_
  intro Y r f p i hi he hv
  exact (Check.and (P:=fun y => ∀ j < i y, T (f y) j) hv (hs p hi he)).congr
    (fun _ => (Nat.forall_lt_succ_right ..).symm)

theorem allFin (hk : Can s k) (T : ∀ x, Fin (k x) → Prop)
    (hs : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      ∀ {i : ∀ y, Fin (k (f y))}, Can r (fun y => (i y).val) →
      Check r (fun y => T (f y) (i y))) :
    Check s (fun x => ∀ i, T x i) := by
  refine (all hk (fun x i => ∀ h : i < k x, T x ⟨i,h⟩) ?_).congr ?_
  · intro Y r f p i hi he
    exact (hs p (i:=fun y => ⟨i y,he y⟩) hi).congr (fun y =>
      ⟨fun h _ => h,fun h => h (he y)⟩)
  · exact fun x => ⟨fun h i => h i i.isLt i.isLt,fun h _ _ _ => h _⟩

end Check

theorem Can.le (h : Can s a) (k : Can s b) : Check s (fun x => a x ≤ b x) :=
  (k.less h).not.congr (fun _ => not_lt)

end BSV2.Appendix.Gen
