import BSV2.AppendixDefinableDigits

/-!
Encoding relations for varying finite types and their products, sums,
option fields and digit vectors. The representation is the original
one used by decodeTemplate, so this verification does not change the
enumeration or the selected certificate.
-/
namespace BSV2.Appendix.Gen
open RAM
variable {X Y : Type} {s : X → Mem} {r : Y → Mem} {f : Y → X}
  {A B : X → Type} {n m : X → ℕ} {c : ∀ x, A x ≃ Fin (n x)}
  {d : ∀ x, B x ≃ Fin (m x)} {a b : ∀ x, A x}

def Given (s : X → Mem) (c : ∀ x, A x ≃ Fin (n x)) (a : ∀ x, A x) :=
  Can s (fun x => (c x (a x)).val)

namespace Given

theorem num (h : Given s c a) : Can s (fun x => (c x (a x)).val) := h

theorem scope (h : Given s c a) (p : Access s r f) :
    Given r (fun y => c (f y)) (fun y => a (f y)) := h.num.scope p

theorem congr (h : Given s c a) (he : ∀ x, a x=b x) : Given s c b :=
  (funext he : a=b) ▸ h

theorem equal (ha : Given s c a) (hb : Given s c b) : Check s (fun x => a x=b x) :=
  (ha.num.equal hb.num).congr (fun x => (Fin.ext_iff.symm.trans (c x).injective.eq_iff))

theorem fst {p : ∀ x, A x × B x}
    (hp : Given s (fun x => prodCode (c x) (d x)) p) (hm : Can s m) :
    Given s c (fun x => (p x).1) := by
  refine (hp.num.div hm).congr ?_
  intro x
  have h := (d x (p x).2).isLt
  rw [prod_val,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,zero_add]

theorem snd {p : ∀ x, A x × B x}
    (hp : Given s (fun x => prodCode (c x) (d x)) p) (hm : Can s m) :
    Given s d (fun x => (p x).2) := by
  refine (hp.num.mod hm).congr ?_
  intro x
  rw [prod_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (d x (p x).2).isLt]

theorem pair {b : ∀ x, B x} (ha : Given s c a) (hb : Given s d b) (hm : Can s m) :
    Given s (fun x => prodCode (c x) (d x)) (fun x => (a x,b x)) :=
  hb.num.add (hm.mul ha.num)

theorem atArg {g : ∀ x, A x → B x} (hg : Given s (fun x => funCode (c x) (d x)) g)
    (ha : Given s c a) (hm : Can s m) : Given s d (fun x => g x (a x)) :=
  (hm.nth hg.num ha.num).congr (fun _ => nth_code ..)

theorem eqNone {o : ∀ x, Option (A x)}
    (ho : Given s (fun x => optCode (c x)) o) : Check s (fun x => o x=none) := by
  refine (ho.num.equal (.const 0)).congr ?_
  intro x
  cases o x with
  | none => exact iff_of_true rfl rfl
  | some i =>
    change (c x i).val+1=0 ↔ some i=none
    simp

theorem the {o : ∀ x, Option (A x)}
    (ho : Given s (fun x => optCode (c x)) o) (h : ∀ x, o x ≠ none) :
    Given s c (fun x => (o x).get (Option.isSome_iff_ne_none.mpr (h x))) := by
  refine (ho.num.sub (.const 1)).congr ?_
  intro x
  have aux (u : Option (A x)) (hu : u ≠ none) :
      (optCode (c x) u).val - 1 = (c x (u.get (Option.isSome_iff_ne_none.mpr hu))).val := by
    cases u with
    | none => contradiction
    | some i => rfl
  exact aux (o x) (h x)

theorem build (hn : Can s n) (hm : Can s m) (g : ∀ x, A x → B x)
    (h : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      ∀ {i : ∀ y, A (f y)}, Given r (fun y => c (f y)) i →
      Given r (fun y => d (f y)) (fun y => g (f y) (i y))) :
    Given s (fun x => funCode (c x) (d x)) g := by
  let v := fun x (i : Fin (n x)) =>
    (d x (g x ((c x).symm i))).val * (m x)^i.val
  refine (hn.finSum v ?_).congr ?_
  · intro Y r f p i hi
    have hi' : Given r (fun y => c (f y)) (fun y => (c (f y)).symm (i y)) :=
      hi.congr (fun _ => by rw [Equiv.apply_symm_apply])
    exact (h p hi').num.mul ((hm.scope p).pow hi)
  · intro x
    change _ = (funCode (c x) (d x) (g x)).val
    rw [funCode,Equiv.trans_apply,finFunctionFinEquiv_apply]
    rfl

end Given

theorem Check.forallCode (hn : Can s n) (c : ∀ x, A x ≃ Fin (n x))
    (P : ∀ x, A x → Prop)
    (hs : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      ∀ {i : ∀ y, A (f y)}, Given r (fun y => c (f y)) i →
      Check r (fun y => P (f y) (i y))) : Check s (fun x => ∀ i, P x i) := by
  refine (allFin hn (fun x i => P x ((c x).symm i)) ?_).congr
    (fun _ => Equiv.forall_congr_right _)
  intro Y r f p i hi
  exact hs p (i:=fun y => (c (f y)).symm (i y)) (hi.congr (fun _ => by rw [Equiv.apply_symm_apply]))

end BSV2.Appendix.Gen
