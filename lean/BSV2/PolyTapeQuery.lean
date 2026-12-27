import BSV2.PolyTapeBase
import BSV2.AppendixParameters

/-! A generated coefficient and source address for a single summand. Both are computed from the numerical parameters at the scale of the original input. -/
namespace BSV2.Appendix.Product.Tape
open BSV2.Appendix.Gen.Emit
open ShortCost
variable {X Y : Type} {Γ : Gen.Emit.Frame X} {Δ : Gen.Emit.Frame Y} {f : Y → X}
  {b l : ℕ} {a i j n q u w c k o A : X → ℕ}
  {t v : X → Tap (ZMod b)}

structure Query (Γ : Gen.Emit.Frame X) (t : X → Tap (ZMod b)) : Prop where
  coeff : Brief Γ (fun x => (t x).coeff.val)
  src : Brief Γ (fun x => (t x).src)

namespace Query

theorem scope (h : Query Γ t) (p : View Γ Δ f) : Query Δ (fun y => t (f y)) :=
  ⟨h.coeff.scope p,h.src.scope p⟩

theorem congr (h : Query Γ t) (he : ∀ x, t x=v x) : Query Γ v :=
  (funext he : t=v) ▸ h

theorem tap {r : X → ZMod b} (hr : Brief Γ (fun x => (r x).val)) (ha : Brief Γ a) :
    Query Γ (fun x => Tap.mk (r x) (a x)) := ⟨hr,ha⟩

theorem scaled (r : ZMod b) (ha : Brief Γ a) : Query Γ (fun x => Tap.mk r (a x)) :=
  ⟨.const r.val,ha⟩

theorem wire (ha : Brief Γ a) : Query (b:=b) Γ (fun x => Tape.wire (a x)) :=
  scaled 1 ha

theorem blank : Query (b:=b) Γ (fun _ => Tape.blank) := ⟨.const _,.const _⟩

theorem splitOn {P : X → Prop} (h : Test Γ P)
    (yes : ∀ {Y : Type} {Δ : Gen.Emit.Frame Y} {f : Y → X}, View Γ Δ f →
      (∀ y, P (f y)) → Query Δ (fun y => t (f y)))
    (no : ∀ {Y : Type} {Δ : Gen.Emit.Frame Y} {f : Y → X}, View Γ Δ f →
      (∀ y, ¬ P (f y)) → Query Δ (fun y => t (f y))) :
    Query Γ t := by
  have aux (v : Tap (ZMod b) → ℕ)
      (proj : ∀ {Y : Type} {Δ : Gen.Emit.Frame Y} {u : Y → Tap (ZMod b)}, Query Δ u →
        Brief Δ (fun y => v (u y))) : Brief Γ (fun x => v (t x)) := by
    refine ⟨h.casesOn (fun p hy => (proj (yes p hy)).num)
      (fun p hn => (proj (no p hn)).num),?_⟩
    let Y := {x // P x}
    let Z := {x // ¬ P x}
    obtain ⟨d,hd⟩ := (proj (yes (Γ.restrict (fun y : Y => y.val)) (fun y => y.property))).short
    obtain ⟨e,he⟩ := (proj (no (Γ.restrict (fun y : Z => y.val)) (fun y => y.property))).short
    refine ⟨max d e,fun x => ?_⟩
    by_cases hx : P x
    · exact (hd ⟨x,hx⟩).trans (Γ.control.mono x (le_max_left ..))
    · exact (he ⟨x,hx⟩).trans (Γ.control.mono x (le_max_right ..))
  exact ⟨aux (fun u => u.coeff.val) (fun h => h.coeff),aux Tap.src (fun h => h.src)⟩

theorem choose {P : X → Prop} [DecidablePred P] (h : Test Γ P) (ht : Query Γ t)
    (hv : Query Γ v) : Query Γ (fun x => if P x then t x else v x) :=
  splitOn h (fun p e => (ht.scope p).congr (fun y => (ite_eq_left (e y)).symm))
    (fun p e => (hv.scope p).congr (fun y => (ite_eq_right (e y)).symm))

theorem copy (ho : Brief Γ o) (hj : Brief Γ j) :
    Query (b:=b) Γ (fun x => Tape.copy (o x) (j x)) :=
  choose (hj.num.equal (.const 0)) (wire ho) blank

end Query

end BSV2.Appendix.Product.Tape
