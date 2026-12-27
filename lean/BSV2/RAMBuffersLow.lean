import BSV2.LunaSpaceTransitionRules

/-! The first three buffers persist across a projection. Slot three receives the result. Higher scratch slots need no initialization on return. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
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
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}
variable {D A₀ B : ∀ y, Plate (u y)} {R S len : X → ℕ}

variable {C C' C'' : ∀ y, Buffers (u y)}
variable {j i : X → ℕ} {a k : ℕ} {rev : Bool}

def low (C : Buffers z) : Buffers z := fun k => if k < 3 then C k else none

theorem Transition.keep_low (h : Transition Γ u rev j C C' R)
    (before : ∀ y k, k < 3 → C' y k = C y k)
    (result : ∀ y, C' y 3 = some (D y)) :
    Transition Γ u rev j C (fun y => putAt (low (C y)) 3 (D y)) R := by
  refine h.weaken ?_
  intro y k _ A hA
  by_cases ha : k = 3
  · subst k
    exact (result y).trans hA
  by_cases hk : k < 3
  · rw [before y k hk]
    simpa only [putAt,low,ha,hk,↓reduceIte] using hA
  simp only [putAt,low,ha,hk,↓reduceIte,reduceCtorEq] at hA

theorem putAt_hi {a k : ℕ} (ha : a < 3) (hk : 3 ≤ k)
    (C : Buffers z) (D : Plate z) : putAt C k D a = C a :=
  ite_eq_right (by omega)

end WideJob
end

end BSV2.RAM.Main.Job
