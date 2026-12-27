import BSV2.RAMEdgeSpec
import BSV2.LunaSelectRead

/-! The bitmap is probed at every address. The candidate loop runs only at marked addresses. -/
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

open SparseCount (choices codeDecode)
open scoped Classical
variable {P : ∀ y, AxisPlan (u y)} {M : ∀ y, MapAt (u y)}
  {x y : ∀ i, AddressAt (u i)} {S₀ : ∀ y, Finset (AddressAt (u y))}
  {a : ∀ i, Fin (points (u i))} {w : ∀ i, Fin (moveCount (u i) (s i))}

def scanFee (z : WideJob p d b) (β : ℕ) (S : Finset (AddressAt z)) (r : ℕ) :=
  points z + S.card * moveCount z β * (r+1)

theorem selected_count {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} (E : I ≃ Fin N)
    (S : Finset I) (r : ℕ) :
    (∑ i : Fin N, ((if E.symm i ∈ S then r else 0)+1)) = N+S.card*r := by
  rw [sum_add_distrib,Equiv.sum_comp E.symm (fun i => if i ∈ S then r else 0),
    ← sum_filter]
  simp [Nat.add_comm]

theorem scanFee_exact (z : WideJob p d b) (β : ℕ) (S : Finset (AddressAt z)) (r : ℕ) :
    (∑ a : Fin (points z), ((if (code z).symm a ∈ S then
      ∑ _ : Fin (moveCount z β), (r+1) else 0)+1)) = scanFee z β S r := by
  rw [selected_count]
  simp [scanFee,Nat.mul_assoc]

theorem point_frozen {a : ∀ y, Fin (points (u y))}
    (h : Frozen Γ (fun i => (a i).val)) :
    Frozen Γ (fun i => (code (u i) ((code (u i)).symm (a i))).val) := by
  simpa only [Equiv.apply_symm_apply] using h

theorem point_wide (t : Live (frame p d b) Γ (fun i => (u i).val))
    (y : ∀ i, AddressAt (u i)) :
    Wide Γ (fun i => (code (u i) (y i)).val) :=
  (point_count (u:=u) t).num.wide.mono fun _ => (Fin.isLt _).le

end WideJob
end

end BSV2.RAM.Main.Job
