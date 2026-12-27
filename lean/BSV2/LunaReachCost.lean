import BSV2.LunaReach

/-! Charge every proposed code at each reachable address, including rejected codes. -/
namespace BSV2.Row
open SparseCount Finset
variable {G : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

def reachScanCost (ps : List (Layer I)) (β : ℕ) (S : Finset (Address I)) :=
  ∑ j ∈ range ps.length, (prefixReach ps β S j).card * (G+1)^β

theorem reachScanCost_eq_codes (ps : List (Layer I)) (β : ℕ) (S : Finset (Address I)) :
    reachScanCost ps β S =
      ∑ j ∈ range ps.length, ∑ _x ∈ prefixReach ps β S j, ∑ _c : Code G β, 1 := by
  simp [reachScanCost]

theorem reachScanCost_le (ps : List (Layer I)) (β : ℕ) (S : Finset (Address I)) :
    reachScanCost ps β S ≤ S.card * budget G β ps.length := by
  let M := (G+1)^β
  have hm : 0 < M := by dsimp [M]; positivity
  have hs : reachScanCost ps β S ≤ S.card * (ps.length * M^ps.length) := by
    unfold reachScanCost
    calc
      _ ≤ ∑ _j ∈ range ps.length, S.card * M^ps.length := by
        apply sum_le_sum
        intro j hj
        calc
          _ ≤ (S.card * M^j) * M :=
            Nat.mul_le_mul_right _ (prefixReach_card_le ps β S j)
          _ = S.card * M^(j+1) := by rw [pow_succ]; ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by
            have := mem_range.mp hj
            omega))
      _ = _ := by simp [sum_const, card_range]; ring
  refine hs.trans (Nat.mul_le_mul_left _ ?_)
  unfold budget
  have hp : M^ps.length ≤ (G+1)^(ps.length*(β+1)) := by
    dsimp only [M]
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by omega)
    exact (Nat.mul_comm β ps.length).le.trans (Nat.mul_le_mul_left _ (by omega))
  exact Nat.mul_le_mul (by omega) hp

end BSV2.Row


