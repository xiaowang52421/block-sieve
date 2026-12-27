import BSV2.RAMPaperBounds

/-! Nonendpoint bounds for the single fixed program. The comparison
parameter is not an input to the program. -/
namespace BSV2.RAM.Main
open Job Cost Filter Asymptotics
open Appendix.Gen Appendix.Gen.Emit
noncomputable section

theorem resolution_amgm (n S : ℕ) (hs : 0 < S) (δ : ℝ) :
    (n.sqrt:ℝ)*(H n:ℝ)^(δ/2) ≤ (S:ℝ)*(H n:ℝ)^δ+(n:ℝ)/(S:ℝ) := by
  have hs' : (0:ℝ) < S := by exact_mod_cast hs
  have hh : (0:ℝ) < H n := by exact_mod_cast H_pos n
  have hp : (H n:ℝ)^δ = ((H n:ℝ)^(δ/2))^2 := by
    rw [← Real.rpow_mul_natCast hh.le]
    congr 1
    ring
  have hn : (n.sqrt:ℝ)^2 ≤ (n:ℝ) := by
    exact_mod_cast (show n.sqrt^2 ≤ n by simpa only [pow_two] using Nat.sqrt_le n)
  have he : (S:ℝ)*((n:ℝ)/(S:ℝ)) = n := by field_simp
  apply le_of_mul_le_mul_left ?_ hs'
  rw [mul_add,he,hp]
  have hnon : 0 ≤ (S:ℝ)*(n.sqrt:ℝ)*(H n:ℝ)^(δ/2) := by positivity
  nlinarith only [hn,hnon,sq_nonneg ((S:ℝ)*(H n:ℝ)^(δ/2)-(n.sqrt:ℝ))]

theorem nonendpoint_bound (hb : 2 ≤ b) :
    ∃ (c : ℕ) (T : ℕ → ℕ) (q : Cmd), TablesWithin b c T q ∧
      (∀ n, Nat.log 2 (n+2) ≤ wordBits n c ∧ wordBits n c ≤ 2*c*Nat.log 2 (n+2)) ∧
      ∀ α : ℝ, 1/2 < α →
        ((fun n => (T n:ℝ)) =O[atTop] Cost.target ((α-1/2)/2)) ∧
        ((fun n => (T n:ℝ)) =O[atTop] Cost.target (α-1/2)) ∧
        (∀ᶠ n : ℕ in atTop, ∀ S : ℕ, 0 < S → S ≤ n.sqrt →
          (T n:ℝ) ≤ (S:ℝ)*(H n:ℝ)^(α-1/2)+(n:ℝ)/(S:ℝ)) := by
  obtain ⟨c,T,q,hq,hw,ht⟩ := uniform_bound hb
  refine ⟨c,T,q,hq,hw,?_⟩
  intro α ha
  have hd : 0 < α-1/2 := by linarith
  have h1 := (ht ((α-1/2)/2) (by linarith)).2
  have h2 := (ht (α-1/2) hd).2
  refine ⟨h1.isBigO,h2.isBigO,?_⟩
  filter_upwards [h1.bound (by norm_num : (0:ℝ)<1)] with n hn
  rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ T n),
    Real.norm_of_nonneg (show 0 ≤ (n.sqrt:ℝ)*(H n:ℝ)^((α-1/2)/2) by positivity),one_mul] at hn
  intro S hs hS
  exact hn.trans (resolution_amgm n S hs (α-1/2))

end
end BSV2.RAM.Main


