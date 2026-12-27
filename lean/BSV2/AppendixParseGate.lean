import BSV2.AppendixParseOp

/-! Decode the three fields of a gate and relate a successful parse to
the numeric code. This information is reused for both evaluation and
the axis-call counter. -/
namespace BSV2.Appendix.Gen
open RAM
variable {K X Y : Type} [CommRing K] {s : X → Mem} {t : Y → Mem} {f : Y → X}
  {A I : X → Type} [∀ x, Fintype (A x)]
  {l q : ℕ} [NeZero l] {r : K ≃ Fin q} {a : ∀ x, A x ≃ Fin (Fintype.card (A x))}
  {n : X → ℕ} {e : ∀ x, I x ≃ Fin (n x)}

structure Ready (s : X → Mem) (r : K ≃ Fin q) (a : ∀ x, A x ≃ Fin (Fintype.card (A x)))
    (e : ∀ x, I x ≃ Fin (n x)) (g : ∀ x, Instr K (A x) l (I x)) : Prop where
  op : Given s (fun x => rawCode (l:=l) r (a x)) (fun x => eraseOp (g x).1)
  left : Given s (fun x => optCode (e x)) (fun x => (g x).2.1)
  right : Given s (fun x => optCode (e x)) (fun x => (g x).2.2)

theorem Ready.scope {g : ∀ x, Instr K (A x) l (I x)} (h : Ready s r a e g) (p : Access s t f) :
    Ready t r (fun y => a (f y)) (fun y => e (f y)) (fun y => g (f y)) :=
  ⟨h.op.scope p,h.left.scope p,h.right.scope p⟩

section Parse
variable {D J : Type} [Fintype D] [DecidableEq D] [DecidableEq K] {i : ℕ}

theorem parseOp_inverse {d : Draft K D l} {w : Op K D l} (h : parseOp d = some w) :
    eraseOp w = d := by
  rcases d with u|p|⟨y,z⟩
  · cases h; rfl
  · rw [parseOp] at h
    split at h <;> cases h
    rfl
  · rw [parseOp] at h
    split at h <;> cases h
    rfl

theorem parseGate_code (a : D ≃ Fin (Fintype.card D)) (e : J ≃ Fin i)
    (k : Fin (instrCount q (Fintype.card D) l i)) {g : Instr K D l J}
    (h : parseGate l r a e k = some g) :
    operandsCode l r a e (eraseOp g.1,g.2) = k := by
  obtain ⟨u,hu,he⟩ := Option.map_eq_some_iff.mp h
  subst g
  simp only [parseOp_inverse hu,Prod.mk.eta,Equiv.apply_symm_apply]

end Parse

variable [∀ x, DecidableEq (A x)] [DecidableEq K]
  {k : ∀ x, Fin (instrCount q (Fintype.card (A x)) l (n x))}

theorem numeric_gate (hn : Can s n) (hk : Can s (fun x => (k x).val))
    (g : ∀ x, Instr K (A x) l (I x))
    (h : ∀ x, parseGate l r (a x) (e x) (k x) = some (g x)) : Ready s r a e g := by
  have hc : Given s
      (fun x => prodCode (rawCode (l:=l) r (a x))
        (prodCode (optCode (e x)) (optCode (e x))))
      (fun x => (eraseOp (g x).1,(g x).2)) :=
    hk.congr fun x => (congrArg Fin.val (parseGate_code _ _ _ (h x))).symm
  have ht := hn.add (.const 1)
  have hw := hc.snd (ht.mul ht)
  exact ⟨hc.fst (ht.mul ht),hw.fst ht,hw.snd ht⟩

theorem check_gate (hm : Can s (fun x => Fintype.card (A x))) (hn : Can s n)
    (hk : Can s (fun x => (k x).val)) :
    Check s (fun x => (parseGate l r (a x) (e x) (k x)).isSome) := by
  let p := fun x => (operandsCode l r (a x) (e x)).symm (k x)
  have hc : Given s
      (fun x => prodCode (rawCode (l:=l) r (a x))
        (prodCode (optCode (e x)) (optCode (e x)))) p := by
    refine hk.congr (fun x => ?_)
    change _ = (operandsCode l r (a x) (e x) (p x)).val
    rw [show p x=_ from rfl,Equiv.apply_symm_apply]
  have ht := hn.add (.const 1)
  exact ((hc.fst (ht.mul ht)).acceptedOp hm).congr (fun x => by
    simp [parseGate,p])

end BSV2.Appendix.Gen
