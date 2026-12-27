import BSV2.RAMSheetApply

/-! Use signed score concentration to pay for all inner products, for either orientation. -/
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
variable [Fact (1<p^(d+1))]

open RowMem
variable {z : WideJob p d b} {v : Request} {β i J : ℕ}
  {m : Mem} {a : ℕ}

theorem centered (z : WideJob p d b) (v : Request) :
    SparseCount.Balanced (scores z v) :=
  SparseCount.signed_balanced _ (Grid.Score.centered _) _

theorem AtScale.small (e : AtScale z v β i) :
    (enabled z v β i).card * blockCount z v β ≤ 2*points z := by
  have h := SparseCount.assigned_le (scores z v) (centered z v)
    (height_lt z.val.n).le β e.pos
  have h₁ := SparseCount.thin_linear (H_pos _) (by decide : 1 ≤ 500) h
  have h₂ : axes z/2^i ≤ 2*H z.val.n := (Nat.div_le_self ..).trans (axes_le z)
  unfold enabled blockCount
  rw [card_map,e.width]
  apply Nat.le_of_mul_le_mul_right _ (H_pos z.val.n)
  exact h₁.trans ((Nat.mul_le_mul_right (points z) h₂).trans_eq (by ring))

theorem mix_estimate {N K R A G U C : ℕ}
    (hm : A*K*R ≤ 2*N*C) (hk : K≤C) :
    Mixer.fee N K R G U A ≤ 3*(C*G*(N*U)) := by
  calc
    _ = (A*K*R+K*N)*G*U := by unfold Mixer.fee; ring
    _ ≤ (2*N*C+C*N)*G*U := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.add_le_add hm (Nat.mul_le_mul_right _ hk)))
    _ = _ := by ring

end WideJob
end

end BSV2.RAM.Main.Job
