import BSV2.LunaSectionGridCapacity
import BSV2.LunaSectionGenericRates

/-! Eventually all visible nonempty grids fit the fixed generator and the
requested cold budget. The threshold is uniform in the grid. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Filter
open BSV2.Appendix.Gen.Emit
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d : ℕ}

private theorem ell_word (n : ℕ) : ell n ≤ n+2 := by
  have hh : H n ≤ n+1 := by
    unfold H
    have h₁ := Nat.log_le_self 2 n.sqrt
    have h₂ := Nat.sqrt_le_self n
    omega
  exact (RAM.ell_le_height n).trans (by omega)

theorem capacity (F : Kernel (p^(d+1))) (b : Family p d) (h : ℕ) :
    ∃ R B, ∀ c ≥ R, ∀ z : WideJob p d b, B ≤ z.val.n → Capacity F c h z := by
  let : NeZero (p^(d+1)) := F.nz
  let e := 4*F.source.degree+50
  let v := Bank.fastConstant (p^(d+1)) F.source.factor
  let R := 2*b.C+b.D+1
  have he : ∀ᶠ n : ℕ in atTop, ∀ c ≥ R, ∀ z : WideJob p d b,
      z.val.n = n → Capacity F c h z := by
    filter_upwards [b.gridRunBounds_eventually h, F.source.generic_rates b.C,
      ell_to_top.eventually (eventually_ge_atTop (max (e+h) v))] with n hready hrate hel
    intro c hc z hz
    subst n
    have hce : e+h ≤ ell z.val.n := (le_max_left ..).trans hel
    have hv : v ≤ ell z.val.n := (le_max_right ..).trans hel
    have hspan : spanAt z.val.n ≤ Supply.padding z.val.n := by
      exact Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.pow_le_pow_right (ell_pos _) (by decide : 4 ≤ 8))
    have hprod : H z.val.n^e * H z.val.n^h ≤ z.val.P.r := by
      rw [← pow_add]
      exact ((span_height hce).trans hspan).trans z.val.size.many
    have hp : H z.val.n^e ≤ z.val.P.r :=
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (H_pos _))).trans hprod
    have hr := hrate (points z) z.property z.val.size.extent
    have ht : F.price (points z) ≤ points z * H z.val.n^e := hr.1
    have hw : F.words (points z) ≤ points z * H z.val.n^e := hr.2.1
    have hm : F.cache (points z) ≤ points z * H z.val.n^e := hr.2.2
    have hwords : points z * H z.val.n^e ≤ z.val.S :=
      Nat.mul_le_mul_left _ hp
    have htime : F.price (points z) ≤ z.val.cold h := by
      apply (Nat.le_div_iff_mul_le (Nat.pow_pos (H_pos _))).mpr
      exact (Nat.mul_le_mul_right _ ht).trans (by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hprod)
    have hsize : z.val.S ≤ (z.val.n+2)^c := by
      calc
        z.val.S = z.val.P.N*z.val.P.r := rfl
        _ ≤ (z.val.n+2)^b.C * (z.val.n+2)^b.C :=
          Nat.mul_le_mul z.val.size.extent z.val.size.groups
        _ = (z.val.n+2)^(2*b.C) := by rw [← pow_add]; congr 1; omega
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by dsimp only [R] at hc; omega)
    have hlevel := ell_word z.val.n
    have hsteps : 2*clockAt z ≤ (z.val.n+2)^c :=
      (z.val.size.steps.trans (Nat.pow_le_pow_left hlevel b.D)).trans
        (Nat.pow_le_pow_right (by omega) (by dsimp only [R] at hc; omega))
    have hlev : ell z.val.n ≤ (z.val.n+2)^c :=
      hlevel.trans (by
        simpa using (Nat.pow_le_pow_right (by omega : 0 < z.val.n+2)
          (by dsimp only [R] at hc; omega : 1 ≤ c)))
    have hpaid : ∀ t, Bank.Paid (F.plan t (points z))
        (ell z.val.n^2) (F.alpha z.val.n) := by
      intro t
      exact (F.source.paid t (Nat.log 2 (points z)) (F.nonneg z.val.n)).mono
        (hv.trans (ell_linear z.val.n (by decide : 1 ≤ 2)))
    exact ⟨hready z.val.key rfl z.property, hsize, hsteps, hlev,
      htime, hw.trans hwords, hm.trans hwords, hpaid, by dsimp only [R] at hc; omega⟩
  obtain ⟨B,hB⟩ := eventually_atTop.mp he
  exact ⟨R,B,fun c hc z hz => hB _ hz c hc z rfl⟩

end BSV2.RAM.GridRun.Job.WideJob