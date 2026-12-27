import BSV2.GridGatesSparse
import BSV2.LunaReachSparseUnit

/-! The sparse tensor theorem with its physical unit-step implementation. -/
namespace BSV2.RAM.GridRun

open SparseCount Coding Row Finset Tensor Tensor.Padding
open Boundary (lanes chunks)
open Appendix.Gen.Emit.Bank Cost Filter Gen
noncomputable section

variable {p ν : ℕ} {α K : ℝ} [Fact (1 < p^(ν+1))]

/-- The same gates and padded family as in `SparseTheorem`, with an explicit
unit-step run and its constant-factor comparison to the macro run. -/
def UnitSparseTheorem (p ν : ℕ) [Fact (1 < p^(ν+1))] (α K : ℝ) (k : ℕ) : Prop :=
  ∃ C n₀ : ℕ, ∀ (X : Type) (x : X → Input p ν) (ps : ∀ i, Layers (x i)) (L : X → ℕ)
    (hne : ∀ i j, Nonempty ((x i).I j)),
    (∀ i, n₀ ≤ (x i).n) →
    (∀ i, Input.UnpaddedBounds K k (L i) (x i) (pieces1 (ps i))) →
    ∃ hs : ∀ i, ((x i).padGrid (pieces1 (ps i))).Size C C,
    ∀ (field : Ext (paddedDomain x (fun i => pieces1 (ps i)) C C hs).scope (fun i => (x i).Q))
      (atlas : Atlas (paddedDomain x (fun i => pieces1 (ps i)) C C hs).scope (fun i => (x i).keys))
      (tables : LocalTables atlas field ps),
      (∀ i, Both (x i).r ((field.basis i).expandMatrix (product (chain (ps i)))) (x i).support
        (gateCost (x i) α (scalarExponent k))) ∧
      (∀ rev, (Original.mk X x ps hne C C hs field atlas tables).UnitScalarAlgorithm rev α)

theorem SparseTheorem.unit (h : SparseTheorem p ν α K k) : UnitSparseTheorem p ν α K k := by
  obtain ⟨C,n₀,h⟩ := h
  refine ⟨C,n₀,?_⟩
  intro X x ps L hne hn hx
  obtain ⟨hs,hh⟩ := h X x ps L hne hn hx
  refine ⟨hs,?_⟩
  intro field atlas tables
  obtain ⟨hg,ha⟩ := hh field atlas tables
  exact ⟨hg,fun rev => (ha rev).unit⟩

theorem sparse_unit_of_listing [Fact p.Prime] [NeZero (p^(ν+1))]
    (k : ℕ) (hK : 0 ≤ K) (hl : 1/2 ≤ α) (hu : α ≤ 1)
    (U : GeneratedShear (p^(ν+1)) α) : UnitSparseTheorem p ν α K k :=
  (sparse_theorem_of_listing k hK hl hu U).unit

theorem sparse_unit (p ν k : ℕ) [Fact p.Prime] [Fact (1 < p^(ν+1))]
    (hK : 0 ≤ K) (hl : 1/2 < α) (hu : α ≤ 1) : UnitSparseTheorem p ν α K k :=
  (sparse_theorem p ν k hK hl hu).unit

end

end BSV2.RAM.GridRun
