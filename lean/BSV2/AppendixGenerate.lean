import BSV2.AppendixJoinTable
import BSV2.AppendixSearch

/-!
Deterministic recursive gate tables for Appendix A. The compile function
accepts only the finite table and the root data, together with erased
dimension proofs. The same table is used to prove correctness, the
integer gate recurrence and the real power bound.
-/
namespace BSV2.Appendix.Gen
variable {K : Type} [CommRing K] [DecidableEq K] {l j k : ℕ} [NeZero l]
  {F : Phase K l} {T : Template K l} {α : ℝ}

abbrev DFTTable (K : Type) (l k : ℕ) := DAG K (Plane l k) (Plane l k)

def recast {a k : ℕ} (he : a=k) (P : DFTTable K l a) : DFTTable K l k := he ▸ P

omit [CommRing K] [DecidableEq K] [NeZero l] in
theorem recast_count {a : ℕ} (he : a=k) (P : DFTTable K l a) :
    (recast he P).count = P.count := by subst a;rfl

omit [DecidableEq K] in
theorem recast_good {a : ℕ} (he : a=k) {P : DFTTable K l a} (h : P.Good (dft F)) :
    (recast he P).Good (dft F) := by subst a;exact h

def assemble (F : Phase K l) (T : Template K l) (hA : 2 ≤ T.width) (hW : 1 ≤ T.rows)
    (hk : reserve T.width T.rows ≤ k)
    (P : DFTTable K l (shorter T.width T.rows k)) : DFTTable K l k :=
  recast (pieces hA hk).2.2.2.2.2
    (joinPass F (padRows hW (spare T.width T.rows k) (T.program P)))

def compile (F : Phase K l) (T : Template K l) (hA : 2 ≤ T.width) (hW : 1 ≤ T.rows)
    (k : ℕ) : DFTTable K l k :=
  if h : reserve T.width T.rows ≤ k then
    assemble F T hA hW h (compile F T hA hW (shorter T.width T.rows k))
  else direct F k
termination_by k
decreasing_by exact (pieces hA h).2.1

theorem compile_good (hA : 2 ≤ T.width) (hW : 1 ≤ T.rows)
    (hT : Implements F T.code (chars F (Fin T.width))) (k : ℕ) :
    (compile F T hA hW k).Good (dft F) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [compile]
    split
    · next hk =>
      exact recast_good _ (join_good F (padRows_good hW _
        (program_good F hT (ih _ (pieces hA hk).2.1))))
    · exact direct_good F k

theorem compile_count (F : Phase K l) (T : Template K l) (hA : 2 ≤ T.width) (hW : 1 ≤ T.rows)
    (k : ℕ) : (compile F T hA hW k).count ≤
      gateCount l T.width T.rows T.code.calls T.code.size hA k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [compile]
    split
    · next hk =>
      rw [assemble,recast_count,join_count,gate_large hA hk,stepGates]
      refine Nat.add_le_add_right ?_ _
      refine Nat.mul_le_mul_left _ ((program_count T _).trans ?_)
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (ih _ (pieces hA hk).2.1)) _
    · next hk =>
      rw [direct_count,gate_small hA (by omega)]

def tensorTable (F : Phase K l) (T : Template K l) (hA : 2 ≤ T.width) (hW : 1 ≤ T.rows)
    (k : ℕ) : DAG K (Fin k → Fin l) (Fin k → Fin l) :=
  ((compile F T hA hW k).pre (some ∘ (vecEquiv l k).symm)).post (vecEquiv l k)

def coefficient (l : ℕ) [NeZero l] (T : Template K l) :=
  2*fixedCost l T.width T.rows T.code.size

variable [Fintype K]

theorem generated (hl : 2 ≤ l) (hj : 1 ≤ j) (ht : Valid F j T)
    (ha : theta j ≤ α) (k : ℕ) :
    let P := tensorTable F T ht.1 ht.2.1 k
    P.Good (tensor l F.root k) ∧
      (P.count:ℝ) ≤ (coefficient l T:ℝ)*(l:ℝ)^k*((k:ℝ)+1)^α := by
  have hg := compile_good ht.1 ht.2.1 (test_sound ht.2.2.2) k
  refine ⟨((hg.input (vecEquiv l k).symm).post (vecEquiv l k)).congr (tensor_eq F),?_⟩
  have hm : ((compile F T ht.1 ht.2.1 k).count:ℝ) ≤
      gateCount l T.width T.rows T.code.calls T.code.size ht.1 k := by
    exact_mod_cast compile_count F T ht.1 ht.2.1 k
  unfold coefficient
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact hm.trans (gate_bound hl ht.1 ht.2.1 hj ht.2.2.1 ha T.code.size k)

theorem generated_net (hl : 2 ≤ l) (hj : 1 ≤ j) (ht : Valid F j T)
    (ha : theta j ≤ α) (k : ℕ) :
    let P := (tensorTable F T ht.1 ht.2.1 k).toNet
    P.run = tensor l F.root k ∧
      (P.size:ℝ) ≤ (coefficient l T:ℝ)*(l:ℝ)^k*((k:ℝ)+1)^α := by
  obtain ⟨hg,hc⟩ := generated hl hj ht ha k
  exact ⟨hg.run,by rw [DAG.size_toNet];exact hc⟩

end BSV2.Appendix.Gen
