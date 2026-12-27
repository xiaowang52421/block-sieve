import BSV2.LunaScaleVDenseLedgerBlocks
import BSV2.LunaSpaceVDenseCost

/-! The full ledger enumerates all cubes. Each coefficient can use the same stacked listing. -/
namespace BSV2.Appendix.Gen.Emit.Grid.LedgerView

open Tensor SparseCount Coding Finset BSV2.Appendix.Gen.Emit.Bank
noncomputable section
variable {b G e : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {E : Type} [CommRing E] [Algebra (ZMod b) E]

theorem full_lift_matrix (C : Radix.Letters I) (Q : Pairs I)
    (A : PowerVec (ZMod b) E e) (v : Cell I e → ZMod b) :
    (fun i : Cell I e => Listed.globalAction Q (tagAt (Layout.full C Q))
      (fun a => v (a,i.2)) i.1) =
      (A.expandMatrix (product (pairFamily Q))).mulVec v := by
  classical
  funext i
  have hz : ∀ q, q ∈ kept Q (univ : Finset (Address I)) ↔
      q ∈ Set.range (tagAt (Layout.full C Q)) :=
    fun q => (tagAt_range (Layout.full C Q) q).symm
  have h := Listed.globalAction_matrix Q (tagAt (Layout.full C Q)) A
    (stable_all Q) hz (fun j (_ : Fin 1) => v j) i.1 i.2 (0 : Fin 1)
  simpa only [mem_univ,ite_true] using h

theorem full_lift_feasible [NeZero b] {α : ℝ} (U : UniformShear b α)
    (C : Radix.Letters I) (Q : Pairs I) (A : PowerVec (ZMod b) E e) :
    Feasible (A.expandMatrix (product (pairFamily Q))).mulVec
      (e * (Listed.globalTable Q (tagAt (Layout.full C Q)) U.table).count) := by
  classical
  have h : Feasible (Listed.globalAction Q (tagAt (Layout.full C Q)))
      (Listed.globalTable Q (tagAt (Layout.full C Q)) U.table).count :=
    ⟨(Listed.globalTable Q (tagAt (Layout.full C Q)) U.table).toNet,
      (Listed.globalTable_good Q (tagAt (Layout.full C Q)) U.table U.good).run,
      (DAG.size_toNet _).le⟩
  have hh := (h.replicate (J:=Fin e)).input
    (fun i : Fin e × Address I => (i.2,i.1))
  rw [Fintype.card_fin] at hh
  have hh' := hh.post (fun i : Cell I e => (i.2,i.1))
  exact hh'.congr (fun v i => congrFun (full_lift_matrix C Q A v) i)

theorem full_lift_bound [NeZero b] {α : ℝ} (U : UniformShear b α) (ha : 0 ≤ α)
    (C : Radix.Letters I) (Q : Pairs I) :
    ((e * (Listed.globalTable Q (tagAt (Layout.full C Q)) U.table).count : ℕ) : ℝ) ≤
      (e:ℝ) * U.factor * (Layout.full C Q).V * ((G:ℝ)+1)^α := by
  classical
  have hz : ∀ q, q ∈ kept Q (univ : Finset (Address I)) ↔
      q ∈ Set.range (tagAt (Layout.full C Q)) :=
    fun q => (tagAt_range (Layout.full C Q) q).symm
  have h := Listed.globalTable_bound Q (tagAt (Layout.full C Q)) U.table U.factor
    (fun k _ => U.count k) ha (stable_all Q) (tagAt_injective _) hz
  have h' : ((Listed.globalTable Q (tagAt (Layout.full C Q)) U.table).count : ℝ) ≤
      (U.factor:ℝ) * (Layout.full C Q).V * ((G:ℝ)+1)^α := h
  simpa only [Nat.cast_mul,mul_assoc] using
    (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) e))

end
end BSV2.Appendix.Gen.Emit.Grid.LedgerView
