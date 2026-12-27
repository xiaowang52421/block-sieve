import BSV2.LunaRatePiece
import BSV2.RAMEmitBound

/-! Bound the actual operations in one sparse layer by the common fee. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open BSV2.RAM Filter Finset
variable {p d b : ℕ} [Fact p.Prime]
local instance pieceProofPowerFact : Fact (1 < p^(d+1)) := ⟨Job.two p d⟩
noncomputable section

private theorem piece_margin (m : ℕ) (hm : 1 ≤ m) :
    3+9*m^5 ≤ 100*m^7 := by
  have h₁ : 1 ≤ m^5 := Nat.pow_pos (by omega)
  have h₂ : m^5 ≤ m^7 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

private theorem points_le_extent (z : WideJob p d b) : points z ≤ extent z := by
  have hr : 0 < rankAt z := lt_of_lt_of_eq z.val.rank_pos (rank_shift z)
  have hp : 0 < z.val.packs :=
    Nat.pos_of_mul_pos_right (z.val.P.lanesPos.trans_le
      (Boundary.chunk_cover z.val.P.r (Boundary.lanes_pos ..)))
  exact (Nat.le_mul_of_pos_right _ hr).trans (Nat.le_mul_of_pos_left _ hp)

theorem pieceBound_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ {p d b : ℕ} [Fact p.Prime]
      (F : Provider (p^(d+1))) (z : WideJob p d b), z.val.n = n →
      ∀ j : ℕ, F.alpha z.val.n ≤ 1 → sparseJ z j → PieceBound F z j := by
  filter_upwards [allowanceAt_le_eventually,
    Cost.ell_to_top.eventually (eventually_ge_atTop 16000)] with n hn he
  intro p d b hp F z hz j ha hs
  subst n
  let m := ell z.val.n+1
  let U := ⌈layerUnit F z j⌉₊
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hu : layerUnit F z j ≤ (U:ℝ) := Nat.le_ceil _
  have hext : extent z ≤ U := by
    have h := (layerUnit_extent F z j he ha).trans hu
    exact_mod_cast h
  have hls : z.val.layerSize ≤ U := by rw [← extent_eq]; exact hext
  have hpt : points z ≤ U := (points_le_extent z).trans hext
  have hc : z.val.cold 4 ≤ U := by
    have hh : (1:ℝ) ≤ H z.val.n := by exact_mod_cast H_pos z.val.n
    have hh' := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ (z.val.cold 4:ℝ)+1 by positivity)
    have h := layerUnit_cold F z j he ha
    have h' : (z.val.cold 4:ℝ) ≤ (U:ℝ) := by linarith only [hh',h,hu]
    exact_mod_cast h'
  have hlen : (sectionProgram z).length ≤ m^5 := calc
    _ = 2*clockAt z := sectionProgram_length z
    _ ≤ (ell z.val.n)^5 := (Nat.le_succ _).trans (clockAt_power z he)
    _ ≤ _ := Nat.pow_le_pow_left (by dsimp [m]; omega) _
  have ha9 (rev : Bool) (i : ℕ) (hi : i < (sectionProgram z).length) :
      allowanceAt F z rev j i + 1 ≤ 9*U := by
    have hi' : i < (ratePlans z).length := (ratePlans_length_program z).symm ▸ hi
    have h := hn F z rfl rev j ha hs i hi'
    have hh : ((allowanceAt F z rev j i+1:ℕ):ℝ) ≤ ((9*U:ℕ):ℝ) := by
      push_cast
      exact h.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
    exact_mod_cast hh
  have hrow (rev : Bool) : rowFee F z rev j ≤ 9*m^5*U := by
    unfold rowFee
    calc
      _ ≤ ∑ _i ∈ range (sectionProgram z).length, 9*U := by
        apply sum_le_sum
        intro i hi
        exact ha9 rev i (mem_range.mp hi)
      _ = (sectionProgram z).length * (9*U) := by
        rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
      _ ≤ m^5*(9*U) := Nat.mul_le_mul_right _ hlen
      _ = _ := by ring
  have hentry (rev : Bool) : (z.val.cold 4+z.val.layerSize) +
      (points z+rowFee F z rev j) ≤ pieceFee F z j := calc
    _ ≤ (U+U)+(U+9*m^5*U) :=
      Nat.add_le_add (Nat.add_le_add hc hls) (Nat.add_le_add hpt (hrow rev))
    _ = (3+9*m^5)*U := by ring
    _ ≤ (100*m^7)*U := Nat.mul_le_mul_right _ (piece_margin m hm)
    _ = _ := rfl
  have hproj (v : Request) : bothFee F 4 z v (betaJ z j) ≤ pieceFee F z j := by
    have hh : (bothFee F 4 z v (betaJ z j):ℝ) ≤ 8*(m:ℝ)*(U:ℝ) := calc
      _ ≤ 8*((ell z.val.n:ℝ)+1)*layerUnit F z j :=
        bothFee_layerUnit F z v j he ha hs
      _ ≤ 8*((ell z.val.n:ℝ)+1)*(U:ℝ) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by simp only [m,Nat.cast_add,Nat.cast_one]
    have hh' : bothFee F 4 z v (betaJ z j) ≤ 8*m*U := by exact_mod_cast hh
    have hpow : m ≤ m^7 := by
      simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 1 ≤ 7))
    exact hh'.trans (Nat.mul_le_mul_right _ (by omega : 8*m ≤ 100*m^7))
  refine ⟨?_,?_,hentry,hproj,?_,?_⟩
  · have h := hentry false
    rw [← extent_eq] at h
    omega
  · have h := hentry false
    rw [← extent_eq] at h
    omega
  · intro rev i hi
    have h := hentry rev
    rw [← extent_eq] at h
    have ha' : allowanceAt F z rev j i + 1 ≤ rowFee F z rev j := by
      unfold rowFee
      exact single_le_sum (f:=fun l => allowanceAt F z rev j l + 1)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    omega
  · have h := hentry false
    omega

end
end BSV2.RAM.Main.Job.WideJob

