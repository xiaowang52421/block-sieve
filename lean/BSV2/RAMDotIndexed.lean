import BSV2.RAMDotAccumulate

/-! Fill successive words with routines of varying cost and preserve all earlier words. The bill includes every loop step, even when its inner loop is empty. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes Finset
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a n m R : X → ℕ} {v w : ∀ x, V b (L x)} {r : X → ZMod b}

variable {F : ∀ x, Fin (n x) → ℕ → Prop} {C : ∀ x, Fin (n x) → ℕ}

def Work.byIndex (Γ : Frame X) (a n : X → ℕ)
    (C : ∀ x, Fin (n x) → ℕ) (F : ∀ x, Fin (n x) → ℕ → Prop) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ ⦃i : ∀ y, Fin (n (f y))⦄, Frozen Δ (fun y => (i y).val) →
    (∀ y, Keeps (a (f y)) (i y).val (Γ.mem (f y)) (Δ.mem y)) →
    Work Δ (fun y => C (f y) (i y)) (fun y w =>
      Keeps (a (f y)+(i y).val) 1 (Δ.mem y) w ∧
      F (f y) (i y) (w (a (f y)+(i y).val)))

theorem Work.indexed (hn : Quick Γ n) (h : Work.byIndex Γ a n C F) :
    Work Γ (fun x => ∑ i, (C x i+1)) (fun x w => Keeps (a x) (n x) (Γ.mem x) w ∧
      ∀ j, F x j (w (a x+j.val))) := by
  let U x (j : ℕ) := if hj : j<n x then C x ⟨j,hj⟩ else 0
  let I x k w := Keeps (a x) k (Γ.mem x) w ∧
    ∀ j : Fin (n x), j.val < k → F x j (w (a x+j.val))
  have init x : I x 0 (Γ.mem x) := ⟨.refl _ _ _,fun _ e => (Nat.not_lt_zero _ e).elim⟩
  refine ((Work.walk (U:=U) hn init ?_).post
    (fun _ _ p => ⟨p.1,fun j => p.2 j j.isLt⟩)).mono ?_
  · intro Y Δ f t i ci hi H
    let j y : Fin (n (f y)) := ⟨i y,hi y⟩
    refine ((h t (i:=j) ci (fun y => (H y).1)).post ?_).mono ?_
    · intro y w hw
      refine ⟨(H y).1.adjacent hw.1,fun r hr => ?_⟩
      rcases (Nat.le_of_lt_succ hr).eq_or_lt with e | e
      · have eq : r=j y := Fin.ext e
        rw [eq]
        exact hw.2
      rw [hw.1 _ (.inl (Nat.add_lt_add_left e _))]
      exact (H y).2 r e
    intro y
    simp only [U,hi y,↓reduceDIte,j,le_refl]
  intro x
  rw [← Fin.sum_univ_eq_sum_range]
  exact le_of_eq (sum_congr rfl fun j _ => by simp only [U,j.isLt,↓reduceDIte])

end BSV2.RAM
