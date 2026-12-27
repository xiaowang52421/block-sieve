import BSV2.LunaSpaceSlots
import BSV2.RAMWarmCapacity
import BSV2.RAMWarmStripe

/-! A common address exponent for the actual frontier scratch space and the
provider's calibrated workspace. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Recovery (block)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Filter
variable {p d b : ℕ} [Fact p.Prime]
noncomputable section

theorem rateCapacity_of_bounds (F : Provider (p^(d+1))) (v : F.Valid) (c : ℕ)
    (hb : ∀ z : WideJob p d b, baseAt z ≤ (z.val.n+2)^c)
    (hp : ∀ z : WideJob p d b, z.val.packs ≤ (z.val.n+2)^c) :
    ∃ N, ∀ z : WideJob p d b, N ≤ z.val.n → Capacity F c 4 z := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (v.for_design c 4)
  refine ⟨N,fun z hz => ⟨?_,hb z,hp z⟩⟩
  have q := hN _ hz _ z.val.ok.resolution (Slice.degree F c) (le_max_left ..)
    p d _ z.val.ok.smooth z.val.design (axes z) (axes_le z) (strideAt z) (min_le_right ..)
  have er : rankAt z = z.val.U := (rank_shift z).symm
  rw [number,er]
  exact q

private theorem base_le_temp (z : WideJob p d b) : baseAt z ≤ tempAt z := by
  unfold tempAt flagRow flagsAt slotAt
  omega

private theorem packs_le_temp (z : WideJob p d b) : z.val.packs ≤ tempAt z := by
  have hn : 0 < points z := by rw [number]; exact positive z
  have hr : 0 < rankAt z := lt_of_lt_of_eq z.val.rank_pos (rank_shift z)
  have hp : z.val.packs ≤ extent z := Nat.le_mul_of_pos_right _ (Nat.mul_pos hn hr)
  unfold tempAt flagRow flagsAt slotAt
  omega

theorem tempAt_capacity (F : Provider (p^(d+1))) (v : F.Valid) :
    ∃ c N, ∀ z : WideJob p d b, N ≤ z.val.n →
      tempAt z ≤ (z.val.n+2)^c ∧ Capacity F (max c 32+1) 4 z := by
  have hb : Wide (frame p d b)
      (fun x => block x.n 13 + x.P.N + (x.P.N+x.P.N)+1) := origin.num.wide
  have hl : Wide (frame p d b) layerSize := layer_size.num.wide
  have ht : Wide (frame p d b) (fun x => 186*tickCount x.n) := clock_frozen.num.wide
  have hn : Wide (frame p d b) (fun x => x.P.N) := shape.cols.num.wide
  have hw : Wide (frame p d b) (fun x =>
      (block x.n 13+x.P.N+(x.P.N+x.P.N)+1 + 8*x.layerSize) +
        (2*(186*tickCount x.n)+1)*x.P.N) :=
    (hb.add ((Bound.const 8).mul hl)).add
      ((((Bound.const 2).mul ht).add (Bound.const 1)).mul hn)
  obtain ⟨c,hc⟩ := hw
  have ht' (z : WideJob p d b) : tempAt z ≤ (z.val.n+2)^c := by
    have h := hc z.val
    change (block z.val.n 13+z.val.P.N+(z.val.P.N+z.val.P.N)+1 +
      8*z.val.layerSize) + (2*(186*tickCount z.val.n)+1)*z.val.P.N ≤ _ at h
    unfold tempAt flagRow flagsAt slotAt
    rw [extent_eq,number]
    exact h
  let C := max c 32+1
  have hC (z : WideJob p d b) : (z.val.n+2)^c ≤ (z.val.n+2)^C :=
    Nat.pow_le_pow_right (by omega) (by dsimp [C]; omega)
  obtain ⟨N,hN⟩ := rateCapacity_of_bounds F v C
    (fun z => (base_le_temp z).trans ((ht' z).trans (hC z)))
    (fun z => (packs_le_temp z).trans ((ht' z).trans (hC z)))
  exact ⟨c,N,fun z hz => ⟨ht' z,hN z hz⟩⟩

end
end BSV2.RAM.Main.Job.WideJob


