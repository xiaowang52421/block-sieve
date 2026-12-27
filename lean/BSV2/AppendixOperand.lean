import BSV2.AppendixSelectOp

/-! Each successful instruction parse supplies three quick fields
for the actual table generator, without running the validator again. -/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {K X Y : Type} [CommRing K] {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {A I : X → Type} [∀ x, Fintype (A x)]
  {l q : ℕ} [NeZero l] {r : K ≃ Fin q} {a : ∀ x, A x ≃ Fin (Fintype.card (A x))}
  {n : X → ℕ} {e : ∀ x, I x ≃ Fin (n x)}

structure Operand (Γ : Frame X) (r : K ≃ Fin q) (a : ∀ x, A x ≃ Fin (Fintype.card (A x)))
    (e : ∀ x, I x ≃ Fin (n x)) (g : ∀ x, Instr K (A x) l (I x)) : Prop where
  op : Coded Γ (fun x => rawCode (l:=l) r (a x)) (fun x => eraseOp (g x).1)
  left : Coded Γ (fun x => optCode (e x)) (fun x => (g x).2.1)
  right : Coded Γ (fun x => optCode (e x)) (fun x => (g x).2.2)

theorem Operand.scope {g : ∀ x, Instr K (A x) l (I x)} (h : Operand Γ r a e g) (p : View Γ Δ f) :
    Operand Δ r (fun y => a (f y)) (fun y => e (f y)) (fun y => g (f y)) :=
  ⟨h.op.scope p,h.left.scope p,h.right.scope p⟩

variable [∀ x, DecidableEq (A x)] [DecidableEq K]
  {k : ∀ x, Fin (instrCount q (Fintype.card (A x)) l (n x))}

theorem operand_of_gate (hn : Quick Γ n) (hk : Quick Γ (fun x => (k x).val))
    (g : ∀ x, Instr K (A x) l (I x))
    (h : ∀ x, parseGate l r (a x) (e x) (k x) = some (g x)) : Operand Γ r a e g := by
  have hc : Coded Γ
      (fun x => prodCode (rawCode (l:=l) r (a x))
        (prodCode (optCode (e x)) (optCode (e x))))
      (fun x => (eraseOp (g x).1,(g x).2)) :=
    hk.congr fun x => (congrArg Fin.val (parseGate_code _ _ _ (h x))).symm
  have ht := hn.add (.const 1)
  have hw := hc.snd (ht.mul ht)
  exact ⟨hc.fst (ht.mul ht),hw.fst ht,hw.snd ht⟩

end BSV2.Appendix.Gen.Emit
