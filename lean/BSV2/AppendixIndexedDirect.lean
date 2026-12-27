import BSV2.AppendixTemplateQueries

/-!
Direct matrix tables are only queried in the bounded reserve, so a
scan of one dense base table is still polynomial in the control base.
-/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {X K : Type} [CommRing K] {Γ : Frame X} {A : X → Type} {m k : X → ℕ}
  {e : ∀ x, A x ≃ Fin (m x)} {q l : ℕ} {r : K ≃ Fin q}

theorem Pointer.row {I : X → Type} {n : X → ℕ} {d : ∀ x, I x ≃ Fin (n x)}
    {a : ∀ x, Option (A x)}
    (ha : Coded Γ (fun x => optCode (e x)) a) (hn : Quick Γ n) :
    Pointer Γ d (fun x => pointer (e x) (a x)) := by
  refine (hn.add ha.num).congr ?_
  intro x
  dsimp only
  cases a x with
  | none => rfl
  | some i =>
    change n x + ((e x i).val+1) = n x+1+(e x i).val
    omega

theorem Indexed.dense (hm : Brief Γ m) (D : ∀ x, Matrix (A x) (A x) K)
    (hd : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i j : ∀ y, A (f y)}, Coded Δ (fun y => e (f y)) i →
        Coded Δ (fun y => e (f y)) j → Scalar Δ r (fun y => D (f y) (i y) (j y))) :
    Indexed Γ r e e (fun x => Gen.dense (e x) (e x) (D x)) := by
  let s := fun x => prodCode (e x) (e x)
  let j := fun x => (idJump (e x)).prod (constantJump (e x))
  have hv := hm.mul hm
  refine ⟨hm.num,hm.num,hv.num,?_,?_⟩
  · intro Y Δ f t i hi
    let a := fun y => (s (f y)).symm (i y)
    have ha : Coded Δ (fun y => prodCode (e (f y)) (e (f y))) a :=
      hi.congr (fun y => congrArg Fin.val ((s (f y)).apply_symm_apply (i y)).symm)
    have hz := hm.num.scope t
    have hl := ha.fst hz
    have hr := ha.snd hz
    refine ⟨hd t hl hr,.const 1,Pointer.input hr,?_⟩
    refine Pointer.row (e:=fun y => s (f y)) (a:=fun y => (j (f y)).prev (a y))
      (Coded.top (hv.scope t)
        (fun y b => (b.1,())=((a y).1,()) ∧
          (s (f y) b).val < (s (f y) (a y)).val)
        (fun y => (j (f y)).prev_spec _) ?_) hz
    intro Z Ξ g p b hb
    have hc := Coded.fst (c:=fun z => e (f (g z))) (d:=fun z => e (f (g z)))
      (p:=b) hb (hz.scope p)
    exact ((hc.equal (hl.scope p)).and (hb.num.less (ha.num.scope p))).congr
      (fun _ => by simp [s])
  · intro Y Δ f t i hi
    refine Pointer.row (e:=fun y => s (f y)) (a:=fun y => (j (f y)).last (i y,()))
      (Coded.top (hv.scope t) (fun y b => (b.1,())=(i y,()))
        (fun y => (j (f y)).last_spec _) ?_) (hm.num.scope t)
    intro Z Ξ g p b hb
    have hc := Coded.fst (c:=fun z => e (f (g z))) (d:=fun z => e (f (g z)))
      (p:=b) hb (hm.num.scope (t.trans p))
    exact (hc.equal (hi.scope p)).congr (fun _ => by simp)

variable [NeZero l]

theorem Indexed.direct (F : Phase K l) (hk : Brief Γ k)
    (hm : Brief Γ (fun x => l^k x)) :
    Indexed Γ r (fun x => planeOrder l (k x)) (fun x => planeOrder l (k x))
      (fun x => Gen.direct F (k x)) := by
  apply Indexed.dense hm
  intro Y Δ f t i j hi hj
  have hd : Scalar Δ (digitEquiv l).symm (fun y => dot (i y) (j y)) := by
    refine Scalar.sum (hk.scope t) (fun _ => Equiv.refl _) (fun y z => i y z*j y z) ?_
    intro Z Ξ g p a ha
    have hb := hk.scope (t.trans p)
    exact ((hi.scope p).digit hb (i:=a) ha).mul ((hj.scope p).digit hb (i:=a) ha)
  exact Quick.finite (fun y => dot (i y) (j y)) (fun z => ((digitEquiv l).symm z).val)
    (Fin.val_injective.comp (digitEquiv l).symm.injective) hd.num (fun z => (r (χ F z)).val)

end BSV2.Appendix.Gen.Emit
