import BSV2.AppendixBlockValue
import BSV2.Stages

/-!
One fixed finite arithmetic package for a single prime-power component.
The actual generator uses its finite ring coding, scalar blocks, one
paired recipe and an explicitly tested template. No stage-dependent
extension data or scalar block is supplied by an existence proof.
-/
namespace BSV2.Appendix.Gen
open Kernel Tensor

structure Engine (R : Type) [CommRing R] where
  E : Type
  [ring : CommRing E]
  [algebra : Algebra R E]
  [finite : Fintype E]
  [dec : DecidableEq E]
  radix : ℕ
  [nonzero : NeZero radix]
  base : radix=2 ∨ radix=3
  rank : ℕ
  positive : 1 ≤ rank
  small : rank ≤ 6
  coding : E ≃ Fin (Fintype.card E)
  phase : Phase E radix
  paired : Paired phase
  leaves : paired.charge 1 ≤ 216
  scalar : ScalarBlock R E rank (ScalarBlock.digits rank)
  restriction : ∃ B : PowerVec R E rank, scalar.Good B
  total : ∀ j, ∃ k, Accept coding phase j k

attribute [instance] Engine.ring Engine.algebra Engine.finite Engine.dec Engine.nonzero

namespace Engine
variable {R : Type} [CommRing R] (A : Engine R) {j : ℕ} {α : ℝ}

abbrev size := Fintype.card A.E
abbrev Source := Template A.E A.radix

theorem range : 2 ≤ A.radix ∧ A.radix ≤ 3 := by rcases A.base with h|h <;> omega

theorem size_bound [Fintype R] : A.size ≤ Fintype.card R ^ 6 := by
  obtain ⟨B,_⟩ := A.restriction
  have h := Fintype.card_le_of_injective B.encode B.encode_injective
  rw [Fintype.card_pi_const] at h
  exact h.trans (Nat.pow_le_pow_right Fintype.card_pos A.small)

def code (j : ℕ) := Nat.find (A.total j)
def source (j : ℕ) : A.Source := winner A.coding A.phase j (A.total j)
def lookup (j b : ℕ) := discover A.coding A.phase j b

theorem lookup_eq (j b : ℕ) : A.lookup j b =
    if A.code j < b then some (A.source j) else none := discover_spec (A.total j) b

theorem valid (j : ℕ) : Valid A.phase j (A.source j) := winner_valid (A.total j)

theorem dimensions (j : ℕ) :
    (A.source j).width ≤ A.code j ∧ (A.source j).rows ≤ A.code j ∧
      (A.source j).code.size ≤ A.code j := winner_le (A.total j)

def table (T : A.Source) (hA : 2 ≤ T.width) (hW : 1 ≤ T.rows) (k : ℕ) : ShearTable R k :=
  ((A.scalar.expand (shearTable A.paired T hA hW k)).pre (some ∘ Prod.fst)).post
    (fun y => (y,⟨0,A.positive⟩))

def charge (T : A.Source) :=
  shearCharge A.paired T * ScalarBlock.digits A.rank

theorem table_correct {T : A.Source} (ht : Valid A.phase j T) (hj : 1 ≤ j)
    (ha : theta j ≤ α) (hα : 0 ≤ α) (k : ℕ) :
    let P := A.table T ht.1 ht.2.1 k
    P.Good (shearPower k) ∧
      (P.count:ℝ) ≤ A.charge T * (2:ℝ)^k * ((k:ℝ)+1)^α := by
  obtain ⟨B,hB⟩ := A.restriction
  obtain ⟨hp,hc⟩ := shearTable_correct A.paired A.range.1 hj ht ha hα k
  have he := ((hB.expand hp).input Prod.fst).post (fun y => (y,⟨0,A.positive⟩))
  refine ⟨he.congr (fun x y => shear_coord B (x ∘ Prod.fst) y ⟨0,A.positive⟩),?_⟩
  change (((shearTable A.paired T ht.1 ht.2.1 k).count * ScalarBlock.digits A.rank:ℕ):ℝ) ≤ _
  rw [charge,Nat.cast_mul,Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans
  exact le_of_eq (by ring)

end Engine
end BSV2.Appendix.Gen
