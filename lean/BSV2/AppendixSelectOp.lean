import BSV2.AppendixSelectQuery

/-! Inspecting a validated instruction requires only its tag, payload
and two source codes. Saturation is safe even for operation types of
very large cardinality. -/
namespace BSV2.Appendix.Gen.Emit
variable {X K : Type} [CommRing K] {Γ : Frame X} {A : X → Type} [∀ x, Fintype (A x)]
  {e : ∀ x, A x ≃ Fin (Fintype.card (A x))} {l q : ℕ} [NeZero l]
  {u : ∀ x, Op K (A x) l} {r : K ≃ Fin q}

def OpTag (r : K ≃ Fin q) (e : ∀ x, A x ≃ Fin (Fintype.card (A x)))
    (u : ∀ x, Op K (A x) l) (Y : Type) (Δ : Frame Y) (f : Y → X) :=
  (∃ a : Y → K × K, (∀ y, u (f y) = .inl (a y)) ∧ Coded Δ (fun _ => prodCode r r) a) ∨
  (∃ a : ∀ y, Sparse K (A (f y)), (∀ y, u (f y) = .inr (.inl (a y))) ∧
    Coded Δ (fun y => sparseCode r (e (f y))) (fun y => (a y).val)) ∨
  (∃ a : ∀ y, A (f y) ≃ Split (A (f y)) l, (∀ y, u (f y) = .inr (.inr (a y))) ∧
    Coded Δ (fun y => permCode l (e (f y))) (fun y => ((a y).toFun,(a y).invFun)))

section
variable {D : Type} [Fintype D] {w : Op K D l}

omit [NeZero l] in
theorem tag_linear {a : K × K} (h : eraseOp w = .inl a) : w = .inl a := by
  rcases w with _|(_|_) <;> cases h
  rfl

omit [NeZero l] in
theorem tag_sparse {b} (h : eraseOp w = .inr (.inl b)) :
    ∃ a : Sparse K D, w = .inr (.inl a) ∧ a.val = b := by
  rcases w with _|(_|_) <;> cases h
  exact ⟨_,rfl,rfl⟩

omit [NeZero l] in
theorem tag_axis {b} (h : eraseOp w = .inr (.inr b)) :
    ∃ a : D ≃ Split D l, w = .inr (.inr a) ∧ (a.toFun,a.invFun) = b := by
  rcases w with _|(_|_) <;> cases h
  exact ⟨_,rfl,rfl⟩

end

theorem Coded.opTag (hu : Coded Γ (fun x => rawCode (l:=l) r (e x))
      (fun x => eraseOp (u x)))
    (hm : Brief Γ (fun x => Fintype.card (A x))) :
    Selection Γ (OpTag r e u) := by
  intro Y Δ f t v k
  refine Coded.splitSum (c:=fun _ => prodCode r r)
    (d:=fun y => sumCode (sparseCode r (e (f y))) (permCode l (e (f y))))
    (p:=fun y => eraseOp (u (f y))) (hu.scope t) (.const _) ?_ ?_
  · intro Z Ξ g p a ha he
    refine k p (.inl ⟨a,?_,ha⟩)
    intro z
    exact tag_linear (he z)
  · intro Z Ξ g p b hb he
    have hz := hb.num.add (.const 1)
    have hw := (hm.scope (t.trans p)).sparse q hz
    refine hb.splitSumClip hw (fun _ => Nat.lt_succ_self _) ?_ ?_
    · intro U Θ j s w hw' hh
      have aux (i : U) : ∃ a : Sparse K (A (f (g (j i)))),
          u (f (g (j i))) = .inr (.inl a) ∧ a.val = w i := by
        have he' := (he (j i)).trans (congrArg Sum.inr (hh i))
        exact tag_sparse he'
      choose a ha hb' using aux
      exact k (p.trans s) (.inr (.inl ⟨a,ha,hw'.congr (fun i => (hb' i).symm)⟩))
    · intro U Θ j s w hw' hh
      have aux (i : U) : ∃ a : A (f (g (j i))) ≃ Split (A (f (g (j i)))) l,
          u (f (g (j i))) = .inr (.inr a) ∧ ((a.toFun,a.invFun) = w i) := by
        have he' := (he (j i)).trans (congrArg Sum.inr (hh i))
        exact tag_axis he'
      choose a ha hb' using aux
      exact k (p.trans s) (.inr (.inr ⟨a,ha,hw'.congr (fun i => (hb' i).symm)⟩))

end BSV2.Appendix.Gen.Emit
