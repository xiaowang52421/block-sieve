import BSV2.GridGatesPaper
import BSV2.GridRunListed
import BSV2.LunaReachScalarAlgorithm

/-! Sparse tensor theorem. A single size threshold precedes the varying family. The same field, axes, layers, support and arrays appear in the circuit and finite instruction statements. -/
namespace BSV2.RAM.GridRun
open SparseCount Coding Row Finset Tensor Tensor.Padding
open Boundary (lanes chunks)
open Appendix.Gen.Emit.Bank Cost Filter
noncomputable section
variable {g p ν b e r h L n t k : ℕ} {α K : ℝ} {I : Fin g → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

open Gen
variable [Fact p.Prime] [Fact (1 < p^(ν+1))] [NeZero (p^(ν+1))]

def SparseTheorem (p ν : ℕ) [Fact (1 < p^(ν+1))] (α K : ℝ) (k : ℕ) : Prop :=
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
      (∀ rev, (Original.mk X x ps hne C C hs field atlas tables).ScalarAlgorithm rev α)

theorem sparse_theorem_of_listing (k : ℕ) (hK : 0 ≤ K) (hl : 1/2 ≤ α) (hu : α ≤ 1)
    (U : GeneratedShear (p^(ν+1)) α) : SparseTheorem p ν α K k := by
  obtain ⟨m,hm⟩ := gates_of_listing k hK hl hu U
  obtain ⟨C,n₀,h₀⟩ := sparse_bound_of_listing (p:=p) (d:=ν) k hK hl hu U
  refine ⟨C,max m n₀,?_⟩
  intro X x ps L hi hn hx
  obtain ⟨hs,h⟩ := h₀ X x ps L hi (fun i => (le_max_right ..).trans (hn i)) hx
  refine ⟨hs,?_⟩
  intro field atlas tables
  exact ⟨fun i => hm (x i) (L i) (ps i) (field.basis i)
    ((le_max_left ..).trans (hn i)) (hi i) (field.pos i) (hx i),
    fun rev => (h field atlas tables rev).scalar⟩

theorem sparse_theorem (p ν k : ℕ) [Fact p.Prime] [Fact (1 < p^(ν+1))]
    (hK : 0 ≤ K) (hl : 1/2 < α) (hu : α ≤ 1) : SparseTheorem p ν α K k := by
  let hp := (Fact.out : p.Prime)
  let : NeZero (p^(ν+1)) := ⟨(pow_pos hp.pos _).ne'⟩
  obtain ⟨U⟩ := prime_power_listing hp ν hl
  exact sparse_theorem_of_listing k hK hl.le hu U

end

end BSV2.RAM.GridRun
