import BSV2.AppendixMatrix

/-! The powered predictor has few incorrect diagonal entries at every
frequency; discrepancies at those entries are units of the extension ring. -/
namespace BSV2.Appendix
open Finset Matrix
variable {K E J : Type} [CommRing K] [CommRing E] {p l M b ν : ℕ}

noncomputable def checks (l M b : ℕ) := rowCount l M b / (2*M^3)

def corrected (F : Phase K l) (π : K →+* E) (p ν : ℕ) (k : Plane l M) (r : Rows l M b) :=
  (π (predictor F r.2 k))^powerExp p l ν

def bad [Fintype J] [DecidableEq E] (v : J → E) (z : E) := univ.filter fun i => v i ≠ z

theorem corrected_unit [Fact p.Prime] (B : LocalData K p ν)
    (hl : l=2 ∨ l=3) (hpl : p.Coprime l) (F : Phase K l) (π : K →+* E)
    (k : Plane l M) (r : Rows l M b) :
    corrected F π p ν k r = π (phaseProduct F k) ∨
      IsUnit (corrected F π p ν k r - π (phaseProduct F k)) :=
  B.repaired_map π (radix_prime hl) hpl (phaseProduct_period F k) _

variable [NeZero l] [NeZero b]

theorem powered_pencil (F : Phase K l) (G : Phase E b) (π : K →+* E)
    (hM : 0 < M) (hb : span M+1 ≤ b) (p ν : ℕ) :
    ∃ B : Input l M → Matrix (Rows l M b) (Rows l M b) E,
      ∀ k, (matrixPencil (mapPhase π F) B k)^(b*powerExp p l ν) =
        diagonal (corrected (b:=b) F π p ν k) := by
  obtain ⟨B,hB⟩ := matrix_predictor F G π hM hb
  refine ⟨B,fun k => ?_⟩
  rw [pow_mul,hB,diagonal_pow]
  rfl

theorem bad_card [DecidableEq E] (hl : l=2 ∨ l=3) (hpl : p.Coprime l) (hM : 0 < M)
    (F : Phase K l) (π : K →+* E) (ν : ℕ) (k : Plane l M) :
    (bad (corrected (b:=b) F π p ν k) (π (phaseProduct F k))).card ≤ checks l M b := by
  have hs : bad (corrected (b:=b) F π p ν k) (π (phaseProduct F k)) ⊆
      (univ : Finset (Copies l M b)) ×ˢ outliers k := by
    intro r hr
    refine mem_product.mpr ⟨mem_univ _,?_⟩
    by_contra hn
    apply (mem_filter.mp hr).2
    rw [corrected,predictor_eq F hn,← map_pow,
        powerExp_fixes (radix_prime hl) hpl ν (phaseProduct_period F k)]
  refine (card_le_card hs).trans ?_
  rw [card_product,card_univ,plane_card,checks,rowCount]
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*M^3)).mpr
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (outliers_le hl hM k)

end BSV2.Appendix
