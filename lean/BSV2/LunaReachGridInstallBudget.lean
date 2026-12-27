import BSV2.LunaReachGridPositions

/-! Charge a fixed number of full address passes to the cold budget. -/
namespace BSV2.RAM.GridRun.Job
open Cost Boundary Appendix.Gen.Emit Gen Filter Supply
noncomputable section
variable {p d : ℕ} {b : Family p d}

theorem grid_setup_below (x : Job p d b) {k h : ℕ}
    (he : RAM.limit x.n^(k+h) ≤ Supply.padding x.n) :
    x.P.N * RAM.limit x.n^k ≤ x.cold h := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (H_pos x.n))).mpr
  change x.P.N * RAM.limit x.n^k * H x.n^h ≤ x.P.N*x.P.r
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    RAM.limit x.n^k * H x.n^h ≤ RAM.limit x.n^k * RAM.limit x.n^h :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Gen.limit_height _) _)
    _ = RAM.limit x.n^(k+h) := (pow_add ..).symm
    _ ≤ x.P.r := he.trans x.size.many

theorem grid_charge {X : Type} {Γ : Frame X} {f : X → Job p d b}
    {R : X → ℕ} {P : X → Mem → Prop} (h k : ℕ) (q : Work Γ R P)
    (hr : ∀ y, R y ≤ 3*((f y).P.N * RAM.limit (f y).n^k)) :
    Work Γ (fun y => (f y).cold h) P := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (Gen.limit_absorb (k+h))
  apply q.cost (.const (3*((B+2)^b.C * (B+2)^k)+3))
  intro y
  have e := hr y
  by_cases hy : B ≤ (f y).n
  · have u := grid_setup_below (f y) (hB _ hy)
    have a : R y+1 ≤ ((f y).cold h+1)*3 := by omega
    exact a.trans (Nat.mul_le_mul_left _ (by omega))
  have a := ((f y).size.extent).trans
    (Nat.pow_le_pow_left (show (f y).n+2 ≤ B+2 by omega) b.C)
  have d := ((f y).size.room).trans (show (f y).n+2 ≤ B+2 by omega)
  have e' := e.trans (Nat.mul_le_mul_left 3
    (Nat.mul_le_mul a (Nat.pow_le_pow_left d k)))
  exact (show R y+1 ≤ 3*((B+2)^b.C * (B+2)^k)+3 by omega).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end
end BSV2.RAM.GridRun.Job
