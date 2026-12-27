import BSV2.LunaSectionVDenseRows

/-! Retain the short row's contents as a certificate for any postcondition. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {X : Type} {Γ : Scope X} {N M t R : X → ℕ}
  {P : X → ℕ → ℕ → Mem → Prop}

theorem Strip.capture {Y : Type} {Δ : Scope Y} {n : Y → ℕ}
    {Q : Y → ℕ → Mem → Prop} (h : Strip Δ n Q) :
    Strip Δ n (fun y a w => ∃ v : ℕ → ℕ, ArrayAt w a (n y) v ∧
      ∀ b z, ArrayAt z b (n y) v → Q y b z) := by
  obtain ⟨F,c,hc⟩ := h
  exact ⟨F,c,fun y a w hw => ⟨F y,hw,hc y⟩⟩

def WrittenSpecs (Γ : Scope X) (M t : X → ℕ) (P : X → ℕ → ℕ → Mem → Prop)
    (x : X) (i : ℕ) (w : Mem) :=
  (∀ j < Γ.free x, w j = Γ.mem x j) ∧
    ∀ l < i, ∃ v : ℕ → ℕ, ArrayAt w (t x+l*M x) (M x) v ∧
      ∀ a z, ArrayAt z a (M x) v → P x l a z

theorem Task.fillRowsSpec (hn : Quick Γ.toFrame N) (ht : Read Γ t) (hm : Read Γ M)
    (hle : ∀ x, Γ.free x ≤ t x) (hr : ∀ x, 1 ≤ R x) (hc : Budget Γ.toFrame R N)
    (payload : ∀ ⦃Y : Type⦄ ⦃Δ : Scope Y⦄ ⦃f : Y → X⦄, Link Γ Δ f →
      ∀ ⦃i : Y → ℕ⦄, Calc Δ i → (∀ y, i y < N (f y)) →
        Strip Δ (fun y => M (f y)) (fun y a w => P (f y) (i y) a w)) :
    Task Γ.toFrame R (fun x w =>
      (∀ j < Γ.free x, w j = Γ.mem x j) ∧
      ∀ i < N x, P x i (t x+i*M x) w) := by
  have h : Task Γ.toFrame R (fun x w => WrittenSpecs Γ M t P x (N x) w) := by
    refine Task.loop hn hr (M:=fun _ => 1) (fun _ => le_rfl)
      (hc.mono (fun x => by simp)) (WrittenSpecs Γ M t P)
      (fun x => ⟨fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩) ?_
    intro Y Δ f p i hi hil old
    let D : Scope Y := ⟨Δ,fun y => Γ.free (f y),p.wide Γ.room⟩
    have q : Link Γ D f := ⟨p,fun _ => le_rfl,fun y j hj => (old y).1 j hj⟩
    have ri : Read D i := fun _ _ _ u => hi u.toLive
    have ra : Read D (fun y => t (f y)+i y*M (f y)) :=
      fun _ _ _ u => ((ht.scope q) u).add ((ri u).mul ((hm.scope q) u))
    have ha : ∀ y, D.free y ≤ t (f y)+i y*M (f y) :=
      fun y => (hle (f y)).trans (Nat.le_add_right ..)
    apply (((payload q ri.calc hil).capture).taskAt ra ha).weaken
    intro y w hw
    obtain ⟨row,hpre⟩ := hw
    refine ⟨fun j hj => (hpre j (hj.trans_le (ha y))).trans ((old y).1 j hj),?_⟩
    intro l hl
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hli|rfl
    · obtain ⟨v,hv,hvP⟩ := (old y).2 l hli
      refine ⟨v,?_,hvP⟩
      intro j hj
      have hmul := Nat.mul_le_mul_right (M (f y)) (Nat.succ_le_of_lt hli)
      rw [Nat.succ_mul] at hmul
      have haddr : t (f y)+l*M (f y)+j < t (f y)+i y*M (f y) := by omega
      exact (hpre _ haddr).trans (hv j hj)
    exact row
  apply h.weaken
  intro x w hw
  refine ⟨hw.1,fun i hi => ?_⟩
  obtain ⟨v,hv,hvP⟩ := hw.2 i hi
  exact hvP _ _ hv

end BSV2.RAM.Gen