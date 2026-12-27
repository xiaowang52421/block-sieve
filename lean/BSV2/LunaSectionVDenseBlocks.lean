import BSV2.LunaSectionVDenseSpec

/-! Write blocks using a wide-cost generator with prefix-stable postconditions. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {X : Type} {Γ : Scope X} {N M t V : X → ℕ}
  {P : X → ℕ → ℕ → Mem → Prop}

/-- A written block's claim survives any later change beyond its end. -/
def WrittenBlocks (Γ : Scope X) (M t : X → ℕ) (P : X → ℕ → ℕ → Mem → Prop)
    (x : X) (i : ℕ) (w : Mem) :=
  (∀ j < t x, w j = Γ.mem x j) ∧
    ∀ l < i, ∀ z : Mem, (∀ j < t x+(l+1)*M x, z j=w j) →
      P x l (t x+l*M x) z

theorem Task.fillBlocks (hn : Quick Γ.toFrame N) (sn : Short Γ.toFrame N)
    (ht : Read Γ t) (hm : Read Γ M) (hle : ∀ x, Γ.free x ≤ t x)
    (hv : ∀ x, 1 ≤ V x)
    (payload : ∀ ⦃Y : Type⦄ ⦃Δ : Scope Y⦄ ⦃f : Y → X⦄, Link Γ Δ f →
      ∀ ⦃i : Y → ℕ⦄, Read Δ i →
        Read Δ (fun y => t (f y)+i y*M (f y)) →
        (∀ y, i y < N (f y)) →
        (∀ y, Δ.free y ≤ t (f y)+i y*M (f y)) →
        Task Δ.toFrame (fun y => V (f y)) (fun y w =>
          (∀ j < t (f y)+i y*M (f y), w j=Δ.mem y j) ∧
          ∀ z : Mem, (∀ j < t (f y)+(i y+1)*M (f y), z j=w j) →
            P (f y) (i y) (t (f y)+i y*M (f y)) z)) :
    Task Γ.toFrame V (fun x w => WrittenBlocks Γ M t P x (N x) w) := by
  have hc : Budget Γ.toFrame V (fun x => N x*V x) :=
    ((Budget.identity Γ.toFrame V).mul sn).mono (fun x => (Nat.mul_comm (N x) (V x)).le)
  refine Task.loop hn hv hv hc (WrittenBlocks Γ M t P)
    (fun x => ⟨fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩) ?_
  intro Y Δ f p i hi hil old
  let D : Scope Y := ⟨Δ,fun y => Γ.free (f y),p.wide Γ.room⟩
  have q : Link Γ D f := ⟨p,fun _ => le_rfl,
    fun y j hj => (old y).1 j (hj.trans_le (hle _))⟩
  have ri : Read D i := fun _ _ _ u => hi u.toLive
  have ra : Read D (fun y => t (f y)+i y*M (f y)) :=
    fun _ _ _ u => ((ht.scope q) u).add ((ri u).mul ((hm.scope q) u))
  have ha : ∀ y, D.free y ≤ t (f y)+i y*M (f y) :=
    fun y => (hle _).trans (Nat.le_add_right ..)
  apply (payload q ri ra hil ha).weaken
  intro y w hw
  refine ⟨fun j hj => (hw.1 j (hj.trans_le (Nat.le_add_right ..))).trans
    ((old y).1 j hj),?_⟩
  intro l hl z hz
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hli|rfl
  · have hmul : (l+1)*M (f y) ≤ i y*M (f y) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hli)
    exact (old y).2 l hli z (fun j hj =>
      ((hz j hj).trans (hw.1 j (hj.trans_le (Nat.add_le_add_left hmul _)))))
  exact hw.2 z hz

end BSV2.RAM.Gen