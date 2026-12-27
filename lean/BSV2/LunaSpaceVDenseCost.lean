import BSV2.LunaSpaceVDenseMatrixMask
import BSV2.ShearListing

/-! Charge the concrete stacked gates by the volume of the retained cubes. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Listed
open Tensor SparseCount Finset BSV2.Appendix.Gen.Emit.Bank
noncomputable section
variable {b G m : ℕ} {α : ℝ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  (Q : Pairs I) (z : Fin m → Tags Q) {S : Finset (Address I)}

theorem globalTable_bound (T : ∀ k, ShearTable (ZMod b) k) (v : ℕ)
    (ht : ∀ k ≤ G, ((T k).count : ℝ) ≤ v*(2:ℝ)^k*((k:ℝ)+1)^α) (ha : 0 ≤ α)
    (hs : stable Q S) (hi : Function.Injective z)
    (hz : ∀ q, q ∈ kept Q S ↔ q ∈ Set.range z) :
    ((globalTable Q z T).count : ℝ) ≤ (v:ℝ)*S.card*((G:ℝ)+1)^α := by
  classical
  have hZ : Finset.univ.image z = kept Q S := by
    ext q
    simpa only [mem_image,mem_univ,true_and,Set.mem_range] using (hz q).symm
  have hV : (∑ i : Fin m, 2^dim Q (z i)) = S.card := by
    calc
      _ = ∑ q ∈ kept Q S, 2^dim Q q := by
        rw [← hZ, sum_image]
        exact fun _ _ _ _ h => hi h
      _ = _ := cube_volume hs
  have hVr : (∑ i : Fin m, (2:ℝ)^dim Q (z i)) = S.card := by exact_mod_cast hV
  rw [globalTable_count,Nat.cast_sum]
  calc
    _ ≤ ∑ i : Fin m, (v:ℝ)*2^dim Q (z i)*((G:ℝ)+1)^α := by
      refine sum_le_sum fun i _ => ?_
      have hd : dim Q (z i) ≤ G := by
        have h := dim_le (P:=Q) (J:=univ) (by simp [confined]) (z i)
        simpa using h
      exact (ht _ hd).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (add_le_add_left (Nat.cast_le.mpr hd) _) ha)
        (by positivity))
    _ = _ := by rw [← sum_mul, ← mul_sum, hVr]

theorem globalTable_cost [NeZero b] (U : GeneratedShear b α) (ha : 0 ≤ α)
    (hs : stable Q S) (hi : Function.Injective z)
    (hz : ∀ q, q ∈ kept Q S ↔ q ∈ Set.range z) :
    ((globalTable Q z U.table).count : ℝ) ≤ (U.factor:ℝ)*S.card*((G:ℝ)+1)^α :=
  globalTable_bound Q z U.table U.factor (fun k _ => U.count k) ha hs hi hz

end
end BSV2.Appendix.Gen.Emit.Grid.Listed
