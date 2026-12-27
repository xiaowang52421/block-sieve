import BSV2.GridRunTransition
import BSV2.LunaSectionWalkDown
import BSV2.RAMWorkBranch

/-! A uniform two-piece clock can run the buffer transition in ascending or descending order. The instruction budget includes the branch and loop counters. -/
namespace BSV2.RAM.GridRun.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Finset
variable {p d : ℕ} {b : Family p d} {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)

section
open Appendix.Gen.Emit BSV2.RAM
variable {p d : ℕ} {b : Family p d}
  {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {rev : Bool} {j R : X → ℕ} {C C' : ∀ x, Buffers (u x)}

theorem Transition.branch {P : X → Prop}
    (test : Frozen Γ (fun x => Appendix.Gen.bit (P x)))
    (yes : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, P (f y)) → Transition Δ (fun y => u (f y)) rev (fun y => j (f y))
        (fun y => C (f y)) (fun y => C' (f y)) (fun y => R (f y)))
    (no : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, ¬ P (f y)) → Transition Δ (fun y => u (f y)) rev (fun y => j (f y))
        (fun y => C (f y)) (fun y => C' (f y)) (fun y => R (f y))) :
    Transition Γ u rev j C C' R := by
  intro Y Δ f v h₀
  refine Work.branch (A:=fun y => P (f y)) (test v) ?_ ?_
  · intro Z Θ g t hp
    have hI : ∀ z, Stores (u (f (g z))) rev (j (f (g z))) (C (f (g z))) (Θ.mem z) :=
      fun z => by rw [t.memory z]; exact h₀ (g z)
    refine (((yes (v.trans t.live) hp) (.refl Θ) hI).post ?_)
    intro z w hw
    exact ⟨by rw [← t.memory z]; exact hw.1, hw.2⟩
  · intro Z Θ g t hp
    have hI : ∀ z, Stores (u (f (g z))) rev (j (f (g z))) (C (f (g z))) (Θ.mem z) :=
      fun z => by rw [t.memory z]; exact h₀ (g z)
    refine (((no (v.trans t.live) hp) (.refl Θ) hI).post ?_)
    intro z w hw
    exact ⟨by rw [← t.memory z]; exact hw.1, hw.2⟩


end

section
open Appendix.Gen.Emit
variable {p d : ℕ} {b : Family p d}
  {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {rev : Bool} {j i R : X → ℕ} {C C' : ∀ x, Buffers (u x)}

theorem Transition.parity (hi : Frozen Γ i)
    (even : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, i (f y)%2=0) → Transition Δ (fun y => u (f y)) rev (fun y => j (f y))
        (fun y => C (f y)) (fun y => C' (f y)) (fun y => R (f y)))
    (odd : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, i (f y)%2=1) → Transition Δ (fun y => u (f y)) rev (fun y => j (f y))
        (fun y => C (f y)) (fun y => C' (f y)) (fun y => R (f y))) :
    Transition Γ u rev j C C' R := by
  have ht : Frozen Γ (fun x => Appendix.Gen.bit (i x%2=0)) :=
    fun _ _ _ t => Quick.equal ((hi t).rem (.const 2) (fun _ => by decide)) (.const 0)
  refine Transition.branch ht even ?_
  intro Y Δ f t hn
  apply odd t
  intro y
  have := hn y
  have := Nat.mod_lt (i (f y)) (by decide : 0<2)
  omega


end

section
open Appendix.Gen.Emit BSV2.RAM
variable {p d : ℕ} {b : Family p d}
  {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {rev : Bool} {j a : X → ℕ} {I : ∀ x, ℕ → Buffers (u x)} {U : X → ℕ → ℕ}

theorem Transition.walk (ha : Frozen Γ a)
    (h : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : Y → ℕ⦄, Frozen Δ i → (∀ y, i y < a (f y)) →
      Transition Δ (fun y => u (f y)) rev (fun y => j (f y))
        (fun y => I (f y) (i y)) (fun y => I (f y) (i y+1)) (fun y => U (f y) (i y))) :
    Transition Γ u rev j (fun x => I x 0) (fun x => I x (a x))
      (fun x => ∑ i ∈ Finset.range (a x), (U x i+1)) := by
  intro Y Δ f v h₀
  let J : Y → ℕ → Mem → Prop := fun y i m =>
    Above (baseAt (u (f y))) (Δ.mem y) m ∧
      Stores (u (f y)) rev (j (f y)) (I (f y) i) m
  have hz : ∀ y, J y 0 (Δ.mem y) :=
    fun y => ⟨⟨0, Keeps.refl _ _ _⟩, h₀ y⟩
  have hs : Work.Step Δ (fun y => a (f y)) J (fun y i => U (f y) i) := by
    intro Z Θ g t i hi hil hJ
    have hI : ∀ z, Stores (u (f (g z))) rev (j (f (g z))) (I (f (g z)) (i z))
        (Θ.mem z) := fun z => (hJ z).2
    refine (((h (v.trans t) hi hil) (.refl Θ) hI).post ?_)
    intro z w hw
    exact ⟨Above.trans (hJ z).1 hw.1, hw.2⟩
  exact Work.walk (ha v) hz hs

theorem Transition.walkDown (ha : Frozen Γ a)
    (h : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : Y → ℕ⦄, Frozen Δ i → (∀ y, i y < a (f y)) →
      Transition Δ (fun y => u (f y)) rev (fun y => j (f y))
        (fun y => I (f y) (i y+1)) (fun y => I (f y) (i y)) (fun y => U (f y) (i y))) :
    Transition Γ u rev j (fun x => I x (a x)) (fun x => I x 0)
      (fun x => ∑ i ∈ Finset.range (a x), (U x i+1)) := by
  intro Y Δ f v h₀
  let J : Y → ℕ → Mem → Prop := fun y i m =>
    Above (baseAt (u (f y))) (Δ.mem y) m ∧
      Stores (u (f y)) rev (j (f y)) (I (f y) i) m
  have hz : ∀ y, J y (a (f y)) (Δ.mem y) :=
    fun y => ⟨⟨0, Keeps.refl _ _ _⟩, h₀ y⟩
  have hs : Work.StepDown Δ (fun y => a (f y)) J (fun y i => U (f y) i) := by
    intro Z Θ g t i hi hil hJ
    have hI : ∀ z, Stores (u (f (g z))) rev (j (f (g z))) (I (f (g z)) (i z+1))
        (Θ.mem z) := fun z => (hJ z).2
    refine (((h (v.trans t) hi hil) (.refl Θ) hI).post ?_)
    intro z w hw
    exact ⟨Above.trans (hJ z).1 hw.1, hw.2⟩
  exact Work.walkDown (ha.scope v) hz hs


end

section
open Appendix.Gen.Emit
variable {p d : ℕ} {b : Family p d}

theorem sectionIndex_half_lt (z : WideJob p d b) {i : ℕ}
    (hi : i < (sectionProgram z).length) : i/2 < clockAt z := by
  rw [sectionProgram_length] at hi
  omega

variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {rev : Bool} {j R : X → ℕ} {I : ∀ x, ℕ → Buffers (u x)}

theorem Transition.cycle (t : Live (frame p d b) Γ (fun x => (u x).val))
    (h : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : Y → ℕ⦄, Frozen Δ i → (∀ y, i y < (sectionProgram (u (f y))).length) →
      Transition Δ (fun y => u (f y)) rev (fun y => j (f y))
        (fun y => I (f y) (i y)) (fun y => I (f y) (i y+1)) (fun y => R (f y))) :
    Transition Γ u rev j (fun x => I x 0) (fun x => I x (2*clockAt (u x)))
      (fun x => 2*clockAt (u x)*(R x+1)) := by
  have ha : Frozen Γ (fun x => 2*clockAt (u x)) :=
    (Frozen.const 2).mul ((clock_frozen b).scope t)
  have hw := Transition.walk (u:=u) (rev:=rev) (j:=j) (I:=I) (U:=fun x _ => R x) ha
    (by
      intro Y Δ f v i hi hil
      apply h v hi
      intro y
      rw [sectionProgram_length]
      exact hil y)
  simpa only [Finset.sum_const,Finset.card_range,smul_eq_mul] using hw

theorem Transition.cycleDown (t : Live (frame p d b) Γ (fun x => (u x).val))
    (h : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : Y → ℕ⦄, Frozen Δ i → (∀ y, i y < (sectionProgram (u (f y))).length) →
      Transition Δ (fun y => u (f y)) rev (fun y => j (f y))
        (fun y => I (f y) (i y+1)) (fun y => I (f y) (i y)) (fun y => R (f y))) :
    Transition Γ u rev j (fun x => I x (2*clockAt (u x))) (fun x => I x 0)
      (fun x => 2*clockAt (u x)*(R x+1)) := by
  have ha : Frozen Γ (fun x => 2*clockAt (u x)) :=
    (Frozen.const 2).mul ((clock_frozen b).scope t)
  have hw := Transition.walkDown (u:=u) (rev:=rev) (j:=j) (I:=I) (U:=fun x _ => R x) ha
    (by
      intro Y Δ f v i hi hil
      apply h v hi
      intro y
      rw [sectionProgram_length]
      exact hil y)
  simpa only [Finset.sum_const,Finset.card_range,smul_eq_mul] using hw


end

end WideJob
end

end BSV2.RAM.GridRun.Job
