import BSV2.RAMSamplePair
import BSV2.Assigned

/-! All assigned output coordinates have enough different exact responses. The same choice works for all input series, groups and packed lanes. -/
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

open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
open SparseCount (assigned need)
variable [Fact (1<p^(d+1))]
variable {z : WideJob p d b} {v : Request}

def targets (z : WideJob p d b) (v : Request) (β a : ℕ) :=
  Coding.strip (rankAt z) (assigned (scores z v) (ell z.val.n) β a)

theorem samples_distinct {a β : ℕ} (ha : 1 ≤ a) (hw : v.width=2^a)
    (o : ↥(targets z v β a)) :
    ∃ J : Fin (need (ell z.val.n) β v.width) → Fin (samples z v),
      Function.Injective J ∧ ∀ k, o.val ∈ selectedSites z v (J k).val := by
  unfold samples selectedSites
  rw [hw]
  exact Coding.distinct_samples (scores z v) ha o

theorem samples_exact {a β : ℕ} (ha : 1 ≤ a) (hw : v.width=2^a) (hf : v.adj=false)
    (o : ↥(targets z v β a)) :
    ∃ J : Fin (need (ell z.val.n) β v.width) → Fin (samples z v),
      Function.Injective J ∧ ∀ (Y : Series z v) (i : Fin v.groups) (l : Fin z.val.lanes) k,
        Slice.lane (answers z v Y (J k)) i l o.val =
          (action z v).mulVec (Slice.lane (Y (J k)) i l) o.val := by
  obtain ⟨J,hJ,ho⟩ := samples_distinct ha hw o
  refine ⟨J,hJ,fun Y i l k => ?_⟩
  rw [samples_forward hf]
  exact ite_eq_left (ho k)

end WideJob
end

end BSV2.RAM.Main.Job
