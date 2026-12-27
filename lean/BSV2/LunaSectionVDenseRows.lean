import BSV2.LunaSectionVDenseStrip

/-! Write short rows over a wide index range without requiring a short bound on the range. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {X : Type} {Γ : Scope X} {N M t R : X → ℕ} {F : X → ℕ → ℕ → ℕ}

def WrittenRows (Γ : Scope X) (M t : X → ℕ) (F : X → ℕ → ℕ → ℕ)
    (x : X) (i : ℕ) (w : Mem) :=
  (∀ j < Γ.free x, w j = Γ.mem x j) ∧
    ∀ l < i, ArrayAt w (t x+l*M x) (M x) (F x l)

theorem Task.fillRowsWide (hn : Quick Γ.toFrame N) (ht : Read Γ t) (hm : Read Γ M)
    (hle : ∀ x, Γ.free x ≤ t x) (hr : ∀ x, 1 ≤ R x) (hc : Budget Γ.toFrame R N)
    (payload : ∀ ⦃Y : Type⦄ ⦃Δ : Scope Y⦄ ⦃f : Y → X⦄, Link Γ Δ f →
      ∀ ⦃i : Y → ℕ⦄, Calc Δ i → (∀ y, i y < N (f y)) →
        Strip Δ (fun y => M (f y))
          (fun y a w => ArrayAt w a (M (f y)) (F (f y) (i y)))) :
    Task Γ.toFrame R (fun x w => WrittenRows Γ M t F x (N x) w) := by
  refine Task.loop hn hr (M:=fun _ => 1) (fun _ => le_rfl)
    (hc.mono (fun x => by simp)) (WrittenRows Γ M t F)
    (fun x => ⟨fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩) ?_
  intro Y Δ f p i hi hil old
  let D : Scope Y := ⟨Δ,fun y => Γ.free (f y),p.wide Γ.room⟩
  have q : Link Γ D f := ⟨p,fun _ => le_rfl,fun y j hj => (old y).1 j hj⟩
  have ri : Read D i := fun _ _ _ u => hi u.toLive
  have ra : Read D (fun y => t (f y)+i y*M (f y)) :=
    fun _ _ _ u => ((ht.scope q) u).add ((ri u).mul ((hm.scope q) u))
  have ha : ∀ y, D.free y ≤ t (f y)+i y*M (f y) :=
    fun y => (hle (f y)).trans (Nat.le_add_right ..)
  apply ((payload q ri.calc hil).taskAt ra ha).weaken
  intro y w hw
  obtain ⟨row,hpre⟩ := hw
  refine ⟨fun j hj => (hpre j (hj.trans_le (ha y))).trans ((old y).1 j hj),?_⟩
  intro l hl j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hli|rfl
  · have hmul := Nat.mul_le_mul_right (M (f y)) (Nat.succ_le_of_lt hli)
    rw [Nat.succ_mul] at hmul
    have haddr : t (f y)+l*M (f y)+j < t (f y)+i y*M (f y) := by omega
    exact (hpre _ haddr).trans ((old y).2 l hli j hj)
  exact row j hj

end BSV2.RAM.Gen