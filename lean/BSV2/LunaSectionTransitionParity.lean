import BSV2.LunaSectionTransitionBranch

/-! Branch on the parity of a frozen index. -/
namespace BSV2.RAM.Main.Job.WideJob
open Appendix.Gen.Emit
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]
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
end BSV2.RAM.Main.Job.WideJob
