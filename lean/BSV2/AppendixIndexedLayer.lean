import BSV2.AppendixOperand

/-! Scalar layers, nullable row sources and their exact permutation. -/
namespace BSV2.Appendix.Gen.Emit
variable {X K : Type} {Γ : Frame X} {I A : X → Type} {n m k : X → ℕ}
  {e : ∀ x, I x ≃ Fin (n x)} {s : ∀ x, A x ≃ Fin (m x)}
  {q : ℕ} {r : K ≃ Fin q}

theorem Coded.getWire {a : ∀ x, Option (I x)} {z : ∀ x, A x}
    (ha : Coded Γ (fun x => optCode (e x)) a) (hz : Coded Γ s z) (hm : Quick Γ m) :
    Coded Γ (fun x => optCode (prodCode (e x) (s x))) (fun x => Gen.getWire (a x) (z x)) := by
  unfold Coded
  apply ha.splitOpt
  · exact fun _ he => (Quick.const 0).congr (fun _ => by dsimp only;rw [he];rfl)
  · exact fun p _ hi he => (hi.pair (hz.scope p) (hm.scope p)).some.num.congr
      (fun _ => by dsimp only;rw [he];rfl)

theorem Wire.getWire {a : ∀ x, Option (I x)}
    (ha : Coded Γ (fun x => optCode (e x)) a) (hm : Quick Γ m) :
    Wire Γ s (fun x => optCode (prodCode (e x) (s x))) (fun x => Gen.getWire (a x)) :=
  fun _ _ _ p _ hz => (ha.scope p).getWire hz (hm.scope p)

theorem Wire.chooseRow (hn : Quick Γ n) (hm : Quick Γ (fun x => m x^k x)) :
    Wire Γ (fun x => prodCode (optCode (e x)) (wordCode (s x) (k x)))
      (fun x => sumCode (prodCode (e x) (wordCode (s x) (k x))) (wordCode (s x) (k x)))
      (fun _ => Gen.chooseRow) := by
  intro Y Δ f t i hi
  have hu := hm.scope t
  have hl := Coded.fst hi hu
  have hr := Coded.snd hi hu
  unfold Coded
  apply Coded.splitOpt hl
  · intro Z Ξ g p he
    have h := (hr.scope p).inr (fun z => prodCode (e (f (g z))) (wordCode (s (f (g z))) (k (f (g z)))))
      ((hn.mul hm).scope (t.trans p))
    exact h.num.congr (fun _ => by simp only [Gen.chooseRow,he,Option.elim_none])
  · intro Z Ξ g p a ha he
    have h := (ha.pair (hr.scope p) (hu.scope p)).inl
      (fun z => wordCode (s (f (g z))) (k (f (g z))))
    exact h.num.congr (fun _ => by simp only [Gen.chooseRow,he,Option.elim_some])

theorem Indexed.layer (hn : Quick Γ n) (hm : Quick Γ m) (g : ∀ x, A x → Gate K (I x))
    (step : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i : ∀ y, A (f y)}, Coded Δ (fun y => s (f y)) i →
        Scalar Δ r (fun y => (g (f y) (i y)).a) ∧
        Scalar Δ r (fun y => (g (f y) (i y)).b) ∧
        Coded Δ (fun y => optCode (e (f y))) (fun y => (g (f y) (i y)).left) ∧
        Coded Δ (fun y => optCode (e (f y))) (fun y => (g (f y) (i y)).right)) :
    Indexed Γ r e s (fun x => Gen.layer (s x) (g x)) := by
  refine ⟨hn,hm,hm,?_,fun _ _ _ t _ hi => Pointer.gate (hn.scope t) hi.num⟩
  intro Y Δ f t i hi
  obtain ⟨ha,hb,hl,hr⟩ := step t (i:=fun y => (s (f y)).symm (i y)) (hi.congr
    (fun y => congrArg Fin.val ((s (f y)).apply_symm_apply (i y)).symm))
  refine ⟨ha,hb,(Pointer.opt hl (hn.scope t)).congr ?_,(Pointer.opt hr (hn.scope t)).congr ?_⟩
  · intro y
    change Option.map Sum.inl _ = Option.bind _ (some ∘ Sum.inl)
    cases (g (f y) ((s (f y)).symm (i y))).left <;> rfl
  · intro y
    change Option.map Sum.inl _ = Option.bind _ (some ∘ Sum.inl)
    cases (g (f y) ((s (f y)).symm (i y))).right <;> rfl

end BSV2.Appendix.Gen.Emit
