import BSV2.RAMWarmCapacity
import BSV2.RAMWarmAbsorb

/-! Charge the actual table generation, inverse scatter, and scalar setup
in the constant-control frame. -/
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

theorem positive (z : WideJob p d b) : 0<z.val.P.N :=
  (Nat.pow_pos (by decide : 0<2)).trans_le z.property

theorem scalar {R : X → Mem → Prop} (u : X → WideJob p d b) (h k : ℕ)
    (q : Work Γ (fun y => limit (u y).val.n^k) R) :
    Work Γ (fun y => (u y).val.cold h) R := by
  refine charge_setup (f:=fun y => (u y).val) h k q ?_
  exact fun y => (Nat.le_mul_of_pos_left _ (positive (u y))).trans
    (Nat.le_mul_of_pos_left _ (by decide))

theorem table_run (h : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Work Γ (fun y => (u y).val.cold h) (fun y w =>
      (∃ len, Keeps (tableAt (u y)) len (Γ.mem y) w) ∧
      Directions w (tableAt (u y)) (chart (u y))) := by
  obtain ⟨k,q⟩ := prepare_permutation (u:=u) t (tables.scope t)
  refine charge_setup (f:=fun y => (u y).val) h k
    (q.post (fun _ _ hw => ⟨⟨_,hw.1⟩,hw.2⟩)) ?_
  intro y
  have h₁ := Nat.le_mul_of_pos_left (limit (u y).val.n^k) (positive (u y))
  have h₂ := Nat.le_mul_of_pos_right (u y).val.P.N
    (Nat.pow_pos (n:=k) (show 0<limit (u y).val.n from Nat.pow_pos (by decide)))
  rw [Nat.succ_mul]
  omega

end WideJob
end

end BSV2.RAM.Main.Job
