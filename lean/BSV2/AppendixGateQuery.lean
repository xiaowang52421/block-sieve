import BSV2.AppendixPackGate

/-!
A gate is addressed during a suffix pass by its distance from the
end of the table. Prepending a block keeps that distance fixed. The
zero record denotes a query still outside the current suffix.
-/
namespace BSV2.Appendix.Gen.Emit
variable {K I J O : Type} [Zero K] {i : ℕ}

def fetch (P : DAG K I O) (i : ℕ) : Gate K (I ⊕ ℕ) :=
  if h : i < P.count then P.gate ⟨P.count-1-i,by omega⟩ else ⟨0,none,0,none⟩

theorem fetch_safe {P : DAG K I O} (h : P.Safe) (i : ℕ) : Within P.count (fetch P i) := by
  unfold fetch
  split
  · next hi =>
    let j : Fin P.count := ⟨P.count-1-i,by omega⟩
    exact ⟨DAG.before_mono (h.1 j).1 j.isLt.le,DAG.before_mono (h.1 j).2 j.isLt.le⟩
  · exact ⟨fun _ h => (nomatch h),fun _ h => (nomatch h)⟩

theorem fetch_at (P : DAG K I O) (j : Fin P.count) :
    fetch P (P.count-1-j.val) = P.gate j := by
  rw [fetch,dite_eq_left (by omega)]
  exact congrArg P.gate (Fin.ext (by dsimp only;omega))

theorem fetch_prefix (P : DAG K I J) (Q : DAG K J O) (hi : Q.count ≤ i) :
    fetch (P.seq Q) i = fetch P (i-Q.count) := by
  by_cases h : i < P.count+Q.count
  · simp only [fetch,DAG.seq,dite_eq_left h,dite_eq_left (show i-Q.count<P.count by omega),
      dite_eq_left (show P.count+Q.count-1-i<P.count by omega)]
    exact congrArg P.gate (Fin.ext (by dsimp only;omega))
  · simp only [fetch,DAG.seq,dite_eq_right h,dite_eq_right (show ¬i-Q.count<P.count by omega)]

theorem fetch_suffix (P : DAG K I J) (Q : DAG K J O) (hi : i < Q.count) :
    fetch (P.seq Q) i = (fetch Q i).route (DAG.offset P.output P.count) := by
  simp only [fetch,DAG.seq,dite_eq_left (show i < P.count+Q.count by omega),
    dite_eq_left hi,dite_eq_right (show ¬P.count+Q.count-1-i<P.count by omega)]
  exact congrArg (fun j => (Q.gate j).route (DAG.offset P.output P.count))
    (Fin.ext (by dsimp only;omega))

variable {X : Type} {Γ : Frame X} {A B C : X → Type} {a b c z : X → ℕ}
  {e : ∀ x, A x ≃ Fin (a x)} {d : ∀ x, B x ≃ Fin (b x)} {w : ∀ x, C x ≃ Fin (c x)}
  {q : ℕ} {r : K ≃ Fin q}

theorem Indexed.fetch {P : ∀ x, DAG K (A x) (C x)} (h : Indexed Γ r e w P)
    (hz : Quick Γ z) : Fields Γ r e (fun x => Emit.fetch (P x) (z x)) := by
  apply Fields.cases (hz.less h.count)
  · intro Y Δ f p hi
    let j := fun y => (⟨(P (f y)).count-1-z (f y),by have := hi y;omega⟩ : Fin (P (f y)).count)
    refine (h.gate p (i:=j) (((h.count.sub (.const 1)).sub hz).scope p)).congr ?_
    exact fun y => by simp only [Emit.fetch,dite_eq_left (hi y),j]
  · intro Y Δ f p hi
    have he : Fields Δ r (fun y => e (f y))
        (fun _ => ⟨0,none,0,none⟩) :=
      ⟨.const 0,.const 0,Pointer.zero (h.inputs.scope p),Pointer.zero (h.inputs.scope p)⟩
    exact he.congr (fun y => by simp only [Emit.fetch,dite_eq_right (hi y)])

theorem Indexed.fetchStep {P : ∀ x, DAG K (A x) (B x)} {Q : ∀ x, DAG K (B x) (C x)}
    (h : Indexed Γ r e d P) (hz : Quick Γ z) (hc : Quick Γ (fun x => (Q x).count))
    (hq : Fields Γ r d (fun x => Emit.fetch (Q x) (z x))) :
    Fields Γ r e (fun x => Emit.fetch ((P x).seq (Q x)) (z x)) := by
  apply Fields.cases (hz.less hc)
  · intro Y Δ f p hi
    exact ((hq.offset h.outputs h.inputs h.output h.count).scope p).congr
      (fun y => (fetch_suffix _ _ (hi y)).symm)
  · intro Y Δ f p hi
    exact ((h.fetch (hz.sub hc)).scope p).congr
      (fun y => (fetch_prefix _ _ (le_of_not_gt (hi y))).symm)

end BSV2.Appendix.Gen.Emit
