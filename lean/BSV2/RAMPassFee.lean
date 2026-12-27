import BSV2.RAMPassPorts

/-! Common budget for one pass. Constant factors are absorbed only by the uniform command cost rule. -/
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
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}

def passFee (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) :=
  samples z v*(z.val.cold h+1)+scanBill F z v

theorem use_within {R S : X → ℕ} {P : X → Mem → Prop} {A : ℕ}
    (q : Work Γ R P) (h : ∀ x, R x ≤ A*S x) : Work Γ S P := by
  apply q.cost (.const (A+1))
  intro x
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_comm _ A,one_mul,mul_one]
  have := h x
  omega

theorem within_pass {R : X → ℕ} {P : X → Mem → Prop} {A : ℕ}
    (q' : Work Γ R P) (hf : ∀ x, R x ≤ A*scanBill F (u x) (q x)) :
    Work Γ (fun x => passFee F h (u x) (q x)) P :=
  use_within (A:=A) q' fun x => (hf x).trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..))

theorem within_scan (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request)
    (a : Bool) :
    seriesFee F h z {v.expand (aux z v) with adj:=a} ≤ 2*passFee F h z v := by
  change seriesFee F h z (v.expand (aux z v)) ≤ _
  refine (curve_fee F h z v).trans ?_
  unfold passFee scanBill
  omega

end WideJob
end

end BSV2.RAM.Main.Job
