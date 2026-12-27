import BSV2.RAMWorkLoop

/-! Descending visits use the same live loop as ascending visits.
The counter in the body is the next index to be visited. -/
namespace BSV2.RAM.Work
open Appendix.Gen.Emit Finset
variable {X : Type} {Γ : Frame X} {a R : X → ℕ}
  {I : X → ℕ → Mem → Prop} {U : X → ℕ → ℕ}

def StepDown (Γ : Frame X) (a : X → ℕ)
    (I : X → ℕ → Mem → Prop) (U : X → ℕ → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ ⦃i : Y → ℕ⦄, Frozen Δ i → (∀ y, i y < a (f y)) →
    (∀ y, I (f y) (i y+1) (Δ.mem y)) →
      Work Δ (fun y => U (f y) (i y)) (fun y => I (f y) (i y))

theorem walkDown (ha : Frozen Γ a) (hz : ∀ x, I x (a x) (Γ.mem x))
    (h : StepDown Γ a I U) :
    Work Γ (fun x => ∑ i ∈ range (a x), (U x i+1)) (fun x => I x 0) := by
  let J : X → ℕ → Mem → Prop := fun x i m => I x (a x-i) m
  let V : X → ℕ → ℕ := fun x i => U x (a x-(i+1))
  have hjz : ∀ x, J x 0 (Γ.mem x) := by
    simpa only [J,Nat.sub_zero] using hz
  have hj : Step Γ a J V := by
    intro Y Δ f v i hi hlt hin
    let j : Y → ℕ := fun y => a (f y)-(i y+1)
    have hjf : Frozen Δ j := fun _ _ _ t =>
      (ha (v.trans t)).sub ((hi t).add (.const 1))
    have hjlt : ∀ y, j y < a (f y) := by
      intro y
      dsimp only [j]
      have := hlt y
      omega
    have hjin : ∀ y, I (f y) (j y+1) (Δ.mem y) := by
      intro y
      have he : j y+1 = a (f y)-i y := by
        dsimp only [j]
        have := hlt y
        omega
      rw [he]
      exact hin y
    exact h v hjf hjlt hjin
  have hc : (fun x => ∑ i ∈ range (a x), (V x i+1)) =
      (fun x => ∑ i ∈ range (a x), (U x i+1)) := by
    funext x
    have he := sum_range_reflect (fun i => U x i+1) (a x)
    simpa only [V,Nat.sub_sub,Nat.add_comm 1] using he
  have hw := walk ha.num hjz hj
  rw [hc] at hw
  exact hw.post fun x _ hx => by simpa only [J,Nat.sub_self] using hx

theorem loopDown (ha : Frozen Γ a) (hz : ∀ x, I x (a x) (Γ.mem x))
    (h : StepDown Γ a I (fun x _ => R x)) :
    Work Γ (fun x => a x*(R x+1)) (fun x => I x 0) := by
  simpa only [sum_const,card_range,smul_eq_mul] using walkDown ha hz h

theorem scanDown (ha : Frozen Γ a) (hz : ∀ x, I x (a x) (Γ.mem x))
    (h : StepDown Γ a I (fun _ _ => 0)) :
    Work Γ a (fun x => I x 0) := by
  simpa only [zero_add,mul_one] using loopDown (R:=fun _ => 0) ha hz h

end BSV2.RAM.Work
