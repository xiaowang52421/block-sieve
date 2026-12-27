import BSV2.LunaEdgesLabelsRate
import BSV2.LunaSelectMidBounds
import BSV2.Strata

namespace BSV2.Grid

theorem midpointSum_pos {N : ℕ} (hN : 4 ≤ N) : 0 < midpointSum N (2*N) := by
  have hn : 0 < N := by omega
  have hn' : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hb := (midpointSum_bounds hn (by omega : N ≤ 2*N) le_rfl).1
  have he : Real.log (((2*N:ℕ):ℝ)/N) = Real.log 2 := by
    congr 1
    push_cast
    field_simp
  rw [he] at hb
  have hh := mul_le_mul_of_nonneg_left ln_two_lower (show 0 ≤ (N:ℝ)^3 by positivity)
  have h3 : 8*(N:ℝ) ≤ (N:ℝ)^3 := by
    nlinarith [mul_nonneg (show 0 ≤ (N:ℝ) by positivity)
      (show 0 ≤ (N:ℝ)^2-8 by nlinarith)]
  have hp : (0:ℝ) < midpointSum N (2*N) := by linarith
  exact_mod_cast hp

def concreteMidLabels (n S : ℕ) (hs : 32 ≤ S) (hu : S ≤ n.sqrt) : Labels n S :=
  midpointLabelsAt midpointSum n S hs hu
    (fun _ hl hr => midpointSum_bounds (by have := midSize_four n; omega) hl hr)

theorem concreteMidLayers {n S : ℕ} (hs : 32 ≤ S) (hu : S ≤ n.sqrt) (j : ℕ) :
    let L := concreteMidLabels n S hs hu
    (layers n S L.A j).card ≤ 2^(j+1) ∧ (layers n S L.C j).card ≤ 2^(j+1) :=
  ⟨Labels.support_A _ j, Labels.support_C _ j⟩

theorem concreteMidHigh {n S x : ℕ} (hs : 32 ≤ S) (hu : S ≤ n.sqrt)
    (hx : x ∈ initial n.sqrt) :
    let L := concreteMidLabels n S hs hu
    L.A x / S ≤ H n + 2 ∧ L.C x / S ≤ H n + 2 :=
  ⟨Labels.high_A _ hx, Labels.high_C _ hx⟩

end BSV2.Grid
