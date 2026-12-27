import BSV2.Normal
import BSV2.SparseCountPathCost

/-! The support reached by the direct normal branch, charged per proposed code. -/
namespace BSV2.Row
open SparseCount Finset
variable {G : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem advance_card_le (P : Layer I) (β : ℕ) (S : Finset (Address I)) :
    (advance P β S).card ≤ S.card * (G+1)^β := by
  calc
    _ ≤ ∑ x ∈ S, (successors P β x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ S, (G+1)^β := sum_le_sum fun x _ => successors_card P x β
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- The first (j) layers in execution order, with a saturated prefix after the end. -/
def prefixReach : List (Layer I) → ℕ → Finset (Address I) → ℕ → Finset (Address I)
  | _, _, S, 0 => S
  | [], _, S, _+1 => S
  | P::ps, β, S, j+1 => prefixReach ps β (advance P β S) j

theorem prefixReach_card_le (ps : List (Layer I)) (β : ℕ) (S : Finset (Address I)) (j : ℕ) :
    (prefixReach ps β S j).card ≤ S.card * ((G+1)^β)^j := by
  induction j generalizing ps S with
  | zero => simp [prefixReach]
  | succ j ih =>
    cases ps with
    | nil =>
      change S.card ≤ S.card * ((G+1)^β)^(j+1)
      exact Nat.le_mul_of_pos_right _ (by positivity)
    | cons P ps =>
      rw [prefixReach]
      calc
        _ ≤ (advance P β S).card * ((G+1)^β)^j := ih ps _
        _ ≤ (S.card * (G+1)^β) * ((G+1)^β)^j :=
          Nat.mul_le_mul_right _ (advance_card_le P β S)
        _ = _ := by rw [pow_succ]; ring

end BSV2.Row
