import BSV2.AppendixTask

/-! Sequentially materialize a bounded array of query results. The
expression is valid on each memory reached by the loop, including
arbitrary contents of the unwritten suffix. -/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {X : Type} {Γ : Frame X} {R N t : X → ℕ}

theorem array_step {m : Mem} {a i : ℕ} {v : ℕ → ℕ} (h : ArrayAt m a i v) :
    ArrayAt (write m (a+i) (v i)) a (i+1) v := by
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with he|rfl
  · rw [write,ite_eq_right (by omega),h _ he]
  · simp [write]

theorem Task.fill (ht : Frozen Γ t) (hN : Quick Γ N)
    (hr : ∀ x, 1 ≤ R x) (hcost : Budget Γ R N) (v : X → ℕ → ℕ)
    (cell : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, Live Γ Δ f →
      ∀ {i : Y → ℕ}, Quick Δ i → (∀ y, i y<N (f y)) →
      (∀ y, Keeps (t (f y)) (N (f y)) (Γ.mem (f y)) (Δ.mem y)) →
      Quick Δ (fun y => v (f y) (i y))) :
    Task Γ R (fun x w => Keeps (t x) (N x) (Γ.mem x) w ∧ ArrayAt w (t x) (N x) (v x)) := by
  let I := fun x i w => Keeps (t x) i (Γ.mem x) w ∧ ArrayAt w (t x) i (v x)
  refine Task.loop hN hr (M:=fun _ => 1) (fun _ => le_rfl)
    (hcost.mono (fun _ => (mul_one _).le)) I
    (fun _ => ⟨Keeps.refl _ _ _,fun _ h => (Nat.not_lt_zero _ h).elim⟩) ?_
  intro Y Δ f p i hi he h
  have hw := cell p hi.num he (fun y =>
    (h y).1.subset le_rfl (Nat.add_le_add_left (he y).le _))
  exact Task.store ((ht p).add hi.num) hw (fun y =>
    ⟨(h y).1.write_next _,array_step (h y).2⟩)

end BSV2.Appendix.Gen.Emit
