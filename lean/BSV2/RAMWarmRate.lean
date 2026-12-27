import BSV2.RAMWarmDense
import BSV2.RAMLongSupport

/-! Eliminate the job-dependent type indices from the dense running time.
Every quantity is a function of the input size and the fixed design. -/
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

variable {F : Provider (p^(d+1))} {c h : ℕ} {rev : Bool} {i : ℕ}

def rate (F : Provider (p^(d+1))) (h : ℕ) (a : ℕ → ℕ) (n _j : ℕ) :=
  let S := resolution a n
  let L := parameter n
  let U := Seed.rank p L
  let k := chunks (Seed.rows n p L S) (Boundary.lanes (p^(d+1)) (H n))
  let N := Seed.period n p L S
  let G := Axis.count (Supply.primes n p L S U).length
  (S/H n^h+k*N*U)+(Slice.wholeBudget F n S U N 4 h k G+k*N*U)

theorem price_eq (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b)
    {a : ℕ → ℕ} (ha : z.val.a=a ∧ z.val.S=resolution z.val.a z.val.n) (j : ℕ) : fullCost F h z=rate (p:=p) (d:=d) F h a z.val.n j := by
  have er : rankAt z=z.val.U := (rank_shift z).symm
  rw [← ha.1,rate,← ha.2,fullCost,price,er,number]
  rfl

open Filter

theorem threshold (b : ℕ) (v : F.Valid) (h : ℕ) :
    ∃ c B, ∀ x : Job p d b, B ≤ x.n → ∃ e : FitsGrid x, Capacity F c h ⟨x,e⟩ := by
  obtain ⟨c,C,hc⟩ := capacity b v h
  obtain ⟨B,hB⟩ := eventually_atTop.1 (enough_frequencies 3)
  refine ⟨c,max C B,fun x hx => ?_⟩
  have e : FitsGrid x := hB _ ((le_max_right ..).trans hx) _ _ _ _ x.design
    x.ok.resolution x.ok.smooth
  exact ⟨e,hc ⟨x,e⟩ ((le_max_left ..).trans hx)⟩

end WideJob
end

end BSV2.RAM.Main.Job
