import BSV2.RAMBuffersBasic

/-! Composition of buffer transitions while retaining the original resident prefix. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
noncomputable section
variable {p d b : ℕ} [hp : Fact p.Prime]
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {g : Y → X}
variable {u : X → WideJob p d b} {rev : Bool} {j : X → ℕ}
  {C C' C'' : ∀ i, Buffers (u i)} {R S : X → ℕ}

namespace Transition

theorem apply (h : Transition Γ u rev j C C' R)
    (init : ∀ i, Stores (u i) rev (j i) (C i) (Γ.mem i)) :
    Work Γ R (fun i w => Above (baseAt (u i)) (Γ.mem i) w ∧ Stores (u i) rev (j i) (C' i) w) :=
  h (Live.refl Γ) init

theorem scope (h : Transition Γ u rev j C C' R) (v : Live Γ Δ g) :
    Transition Δ (fun y => u (g y)) rev (fun y => j (g y))
      (fun y => C (g y)) (fun y => C' (g y)) (fun y => R (g y)) :=
  fun _ _ _ w init => h (v.trans w) init

theorem seq (h : Transition Γ u rev j C C' R) (k : Transition Γ u rev j C' C'' S) :
    Transition Γ u rev j C C'' (fun i => R i + S i) := by
  intro Y Δ f v init
  refine (h v init).seq ?_
  intro Z Ξ g w H
  refine (k (v.trans w) (fun z => (H z).2)).post ?_
  intro z m hm
  exact ⟨(H z).1.trans hm.1,hm.2⟩

theorem chain (h : Transition Γ u rev j C C' R) (k : Transition Γ u rev j C' C'' R) :
    Transition Γ u rev j C C'' R := by
  intro Y Δ f v init
  exact (h.seq k v init).cost (.const 2) (fun y => by
    change R (f y) + R (f y) + 1 ≤ (R (f y) + 1) * 2
    omega)

end Transition
end
end BSV2.RAM.Main.Job.WideJob

