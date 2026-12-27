import BSV2.RAMOneLane
import BSV2.AppendixQuickLogic

/-! Single-lane read and write queries. Only the alphabet is enumerated.
In particular neither query scans the lane dimension. -/
namespace BSV2.Appendix.Gen.Emit
open RAM RAM.Planes
variable {X : Type} {Γ : Frame X} {b : ℕ} [NeZero b] {z w L : X → ℕ}
  {v : ∀ x, V b (L x)} {i : ∀ x, Fin (L x)} {a c : X → ZMod b}

namespace Quick

omit [NeZero b] in
theorem shiftL (hz : Quick Γ z) (hw : Quick Γ w)
    (hb : Wide Γ (fun x => z x <<< w x)) :
    Quick Γ (fun x => z x <<< w x) := op .shl hz hw hb

omit [NeZero b] in
theorem twoPow (hz : Quick Γ z) (hb : Wide Γ (fun x => 2^z x)) :
    Quick Γ (fun x => 2^z x) := by
  simpa only [Nat.one_shiftLeft] using
    (Quick.const 1).shiftL hz (by simpa only [Nat.one_shiftLeft] using hb)

omit [NeZero b] in
theorem shiftR (hz : Quick Γ z) (hw : Quick Γ w) :
    Quick Γ (fun x => z x >>> w x) :=
  op .shr hz hw (hz.wide.mono fun _ => Nat.shiftRight_le ..)

omit [NeZero b] in
theorem bitAt (hz : Quick Γ z) (hw : Quick Γ w) :
    Test Γ (fun x => (z x).testBit (w x) = true) := by
  apply (((hz.shiftR hw).rem (.const 2) (fun _ => by decide)).equal (.const 1)).congr
  intro x
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,Nat.shiftRight_eq_div_pow]

theorem letter (h : ∀ d : ZMod b, Test Γ (fun x => a x = d)) :
    Quick Γ (fun x => (a x).val) := by
  have s (u : Finset (ZMod b)) :
      Quick Γ (fun x => ∑ d ∈ u, if a x=d then d.val else 0) := by
    induction u using Finset.induction_on with
    | empty => simpa using (Quick.const (Γ:=Γ) 0)
    | @insert d u hd ih =>
      simpa only [Finset.sum_insert hd] using
        ((h d).choose (.const d.val) (.const 0)).add ih
  exact (s Finset.univ).congr fun _ => by simp

theorem lane (hl : Quick Γ L) (hi : Quick Γ (fun x => (i x).val)) (hz : Quick Γ z)
    (h : ∀ x, Rep (v x) (z x)) : Quick Γ (fun x => (v x (i x)).val) :=
  letter fun d => (hz.bitAt (((Quick.const d.val).mul hl).add hi)).congr fun x =>
    (h x).2 d (i x)

theorem signal (hl : Quick Γ L) (hi : Quick Γ (fun x => (i x).val))
    (ha : Quick Γ (fun x => (a x).val)) (hs : Wide Γ (fun x => 2^(b*L x))) :
    Quick Γ (fun x => hot (i x) (a x)) :=
  ((ha.mul hl).add hi).twoPow (hs.mono fun x => (hot_lt (i x) (a x)).le)

theorem replaceLane (hl : Quick Γ L) (hi : Quick Γ (fun x => (i x).val)) (hz : Quick Γ z)
    (h : ∀ x, Rep (v x) (z x)) (hc : Quick Γ (fun x => (c x).val))
    (hs : Wide Γ (fun x => 2^(b*L x))) :
    Quick Γ (fun x => Planes.replace (z x) (i x) (v x (i x)) (c x)) := by
  have r := hl.signal hi (hl.lane hi hz h) hs
  have t := hl.signal hi hc hs
  have u := op .bxor hz r (hs.mono fun x =>
    (Nat.xor_lt_two_pow (h x).1 (hot_lt (i x) (v x (i x)))).le)
  exact op .bxor u t (hs.mono fun x => ((h x).replace (i x) (c x)).1.le)

end Quick
end BSV2.Appendix.Gen.Emit
