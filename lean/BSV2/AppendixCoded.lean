import BSV2.AppendixClipped

/-!
Encoding relations for varying finite types and their products, sums,
option fields and digit vectors. The representation is the original
one used by decodeTemplate, so this verification does not change the
enumeration or the selected certificate.
-/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {A B : X → Type} {n m : X → ℕ} {c : ∀ x, A x ≃ Fin (n x)}
  {d : ∀ x, B x ≃ Fin (m x)} {a b : ∀ x, A x}

def Coded (Γ : Frame X) (c : ∀ x, A x ≃ Fin (n x)) (a : ∀ x, A x) :=
  Quick Γ (fun x => (c x (a x)).val)

namespace Coded

theorem num (h : Coded Γ c a) : Quick Γ (fun x => (c x (a x)).val) := h

theorem scope (h : Coded Γ c a) (p : View Γ Δ f) :
    Coded Δ (fun y => c (f y)) (fun y => a (f y)) := h.num.scope p

theorem congr (h : Coded Γ c a) (he : ∀ x, a x=b x) : Coded Γ c b :=
  (funext he : a=b) ▸ h

theorem equal (ha : Coded Γ c a) (hb : Coded Γ c b) : Test Γ (fun x => a x=b x) :=
  (ha.num.equal hb.num).congr (fun x => (Fin.ext_iff.symm.trans (c x).injective.eq_iff))

theorem fst {p : ∀ x, A x × B x}
    (hp : Coded Γ (fun x => prodCode (c x) (d x)) p) (hm : Quick Γ m) :
    Coded Γ c (fun x => (p x).1) := by
  refine (hp.num.div hm).congr ?_
  intro x
  have h := (d x (p x).2).isLt
  rw [prod_val,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,zero_add]

theorem snd {p : ∀ x, A x × B x}
    (hp : Coded Γ (fun x => prodCode (c x) (d x)) p) (hm : Quick Γ m) :
    Coded Γ d (fun x => (p x).2) := by
  refine (hp.num.mod hm).congr ?_
  intro x
  rw [prod_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (d x (p x).2).isLt]

theorem pair {b : ∀ x, B x} (ha : Coded Γ c a) (hb : Coded Γ d b) (hm : Quick Γ m) :
    Coded Γ (fun x => prodCode (c x) (d x)) (fun x => (a x,b x)) :=
  hb.num.add (hm.mul ha.num)

theorem fstClip {p : ∀ x, A x × B x} {z : X → ℕ}
    (hp : Coded Γ (fun x => prodCode (c x) (d x)) p) (hm : Clipped Γ z m)
    (hz : ∀ x, (prodCode (c x) (d x) (p x)).val < z x) :
    Coded Γ c (fun x => (p x).1) := by
  refine (hm.div hp.num hz).congr ?_
  intro x
  have h := (d x (p x).2).isLt
  rw [prod_val,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,zero_add]

theorem sndClip {p : ∀ x, A x × B x} {z : X → ℕ}
    (hp : Coded Γ (fun x => prodCode (c x) (d x)) p) (hm : Clipped Γ z m)
    (hz : ∀ x, (prodCode (c x) (d x) (p x)).val < z x) :
    Coded Γ d (fun x => (p x).2) := by
  refine (hm.mod hp.num hz).congr ?_
  intro x
  rw [prod_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (d x (p x).2).isLt]

theorem atArgClip {g : ∀ x, A x → B x} {z : X → ℕ}
    (hg : Coded Γ (fun x => funCode (c x) (d x)) g) (ha : Coded Γ c a) (hn : Short Γ n)
    (hm : Clipped Γ z m) (hc : Quick Γ z)
    (hz : ∀ x, (funCode (c x) (d x) (g x)).val < z x) :
    Coded Γ d (fun x => g x (a x)) :=
  (hm.nth hg.num hz ⟨ha.num,hn.mono fun _ => Fin.isLt _ |>.le⟩ hc).congr (fun _ => nth_code ..)

theorem atArg {g : ∀ x, A x → B x} (hg : Coded Γ (fun x => funCode (c x) (d x)) g)
    (ha : Coded Γ c a) (hn : Short Γ n) (hm : Quick Γ m) : Coded Γ d (fun x => g x (a x)) :=
  let hc := hg.num.add (.const 1)
  hg.atArgClip ha hn (hc.clip hm) hc (fun _ => Nat.lt_succ_self _)

theorem eqNone {o : ∀ x, Option (A x)}
    (ho : Coded Γ (fun x => optCode (c x)) o) : Test Γ (fun x => o x=none) := by
  refine (ho.num.equal (.const 0)).congr ?_
  intro x
  cases o x with
  | none => exact iff_of_true rfl rfl
  | some i =>
    change (c x i).val+1=0 ↔ some i=none
    simp

theorem the {o : ∀ x, Option (A x)}
    (ho : Coded Γ (fun x => optCode (c x)) o) (h : ∀ x, o x ≠ none) :
    Coded Γ c (fun x => (o x).get (Option.isSome_iff_ne_none.mpr (h x))) := by
  refine (ho.num.sub (.const 1)).congr ?_
  intro x
  have aux (u : Option (A x)) (hu : u ≠ none) :
      (optCode (c x) u).val - 1 = (c x (u.get (Option.isSome_iff_ne_none.mpr hu))).val := by
    cases u with
    | none => contradiction
    | some i => rfl
  exact aux (o x) (h x)

theorem build (hn : Brief Γ n) (hm : Quick Γ m) (hw : Wide Γ (fun x => m x^n x))
    (g : ∀ x, A x → B x)
    (h : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i : ∀ y, A (f y)}, Coded Δ (fun y => c (f y)) i →
      Coded Δ (fun y => d (f y)) (fun y => g (f y) (i y))) :
    Coded Γ (fun x => funCode (c x) (d x)) g := by
  let v := fun x (i : Fin (n x)) =>
    (d x (g x ((c x).symm i))).val * (m x)^i.val
  have he (x : X) : (∑ i, v x i) = (funCode (c x) (d x) (g x)).val := by
    rw [funCode,Equiv.trans_apply,finFunctionFinEquiv_apply]
    rfl
  refine (hn.num.finSum hn.short v (hw.mono (fun x => (he x).le.trans (Fin.isLt _ |>.le)))
    ?_).congr he
  intro Y Δ f p i hi
  have hi' : Coded Δ (fun y => c (f y)) (fun y => (c (f y)).symm (i y)) :=
      hi.congr (fun _ => by rw [Equiv.apply_symm_apply])
  refine (h p hi').num.mul ((hm.scope p).pow hi
    ((p.short hn.short).mono (fun y => (i y).isLt.le))
    (((Bound.const 1).max (p.wide hw)).mono (fun y => ?_)))
  by_cases ht : 0 < m (f y)
  · exact (Nat.pow_le_pow_right ht (i y).isLt.le).trans (le_max_right _ _)
  · rw [Nat.eq_zero_of_not_pos ht]
    exact (Nat.pow_le_pow_left (by decide : 0 ≤ 1) _).trans
      ((one_pow _).le.trans (le_max_left _ _))

end Coded

theorem Test.forallCode (hn : Brief Γ n) (c : ∀ x, A x ≃ Fin (n x))
    (P : ∀ x, A x → Prop)
    (hs : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i : ∀ y, A (f y)}, Coded Δ (fun y => c (f y)) i →
      Test Δ (fun y => P (f y) (i y))) : Test Γ (fun x => ∀ i, P x i) := by
  refine (allFin hn.num hn.short (fun x i => P x ((c x).symm i)) ?_).congr
    (fun _ => Equiv.forall_congr_right _)
  intro Y Δ f p i hi
  exact hs p (i:=fun y => (c (f y)).symm (i y)) (hi.congr (fun _ => by rw [Equiv.apply_symm_apply]))

end BSV2.Appendix.Gen.Emit
