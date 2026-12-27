import BSV2.LunaSpaceGridPassLayout
import BSV2.LunaSpaceGridHeader
import BSV2.LunaSectionGridSheetBudget

/-! Polynomial estimates for every visible request, with constants depending
only on the two input exponents. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}

def passExponent (b : Family p d) := 3 * Input.exponent b.C b.D + 32

private theorem pass_product {x y t i j : ℕ} (hx : x ≤ t^i) (hy : y ≤ t^j) :
    x*y ≤ t^(i+j) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

omit [Fact p.Prime] in
theorem pass_fields (z : WideJob p d b) :
    points z ≤ (z.val.n+2)^(Input.exponent b.C b.D) ∧
    rankAt z ≤ (z.val.n+2)^(Input.exponent b.C b.D) ∧
    z.val.P.r ≤ (z.val.n+2)^(Input.exponent b.C b.D) :=
  ⟨z.val.size.header_bound 1, z.val.size.header_bound 3, z.val.size.header_bound 2⟩

omit [Fact p.Prime] in
theorem pass_samples (z : WideJob p d b) (v : Request) : samples z v ≤ (z.val.n+2)^2 := by
  have h := (axes_le z).trans (Nat.mul_le_mul_left 2 (Input.Size.height_le (x:=z.val.P)))
  exact (Nat.div_le_self ..).trans (h.trans (by nlinarith [Nat.zero_le (z.val.n^2)]))

theorem pass_aux (z : WideJob p d b) (v : Request) : aux z v ≤ (z.val.n+2)^3 := by
  have hs : samples z v ≤ 2*H z.val.n := (Nat.div_le_self ..).trans (axes_le z)
  have hu : aux z v ≤ 4*ell z.val.n := (Curve.rank_le ..).trans
    ((Nat.mul_le_mul_left 2
      (SparseCount.extDegree_le (Fact.out : p.Prime).two_le (height_lt _) hs)).trans
      (by have := ell_pos z.val.n; omega))
  have he : ell z.val.n ≤ z.val.n+2 := z.val.size.ell_height.trans (Input.Size.height_le (x:=z.val.P))
  have ht : 4 ≤ (z.val.n+2)^2 := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left (by omega) _)
  calc
    aux z v ≤ 4*ell z.val.n := hu
    _ ≤ (z.val.n+2)^2*(z.val.n+2) := Nat.mul_le_mul ht he
    _ = _ := (pow_succ ..).symm

omit [Fact p.Prime] in
theorem pass_groups (z : WideJob p d b) (v : Request) (β : ℕ) :
    groupCount z (blockCount z v β) ≤ (z.val.n+2)^(Input.exponent b.C b.D) := by
  have h : 0 < blockCount z v β * z.val.lanes :=
    Nat.mul_pos (SparseCount.need_pos ..) (Boundary.lanes_pos ..)
  exact (Gen.chunks_bound h).trans (pass_fields z).2.2

theorem pass_columns (z : WideJob p d b) (v : Request) : columns z v ≤ (z.val.n+2)^5 :=
  pass_product (pass_samples z v) (pass_aux z v)

theorem pass_length (z : WideJob p d b) (v : Request) :
    BSV2.RAM.Hankel.length (aux z v) (samples z v) ≤ (z.val.n+2)^12 := by
  have hu := pass_aux z v
  have hs := pass_samples z v
  have ht : 2 ≤ (z.val.n+2)^1 := by simp
  have hc : aux z v * (aux z v * aux z v) ≤ (z.val.n+2)^9 :=
    pass_product hu (pass_product hu hu)
  exact pass_product hc (pass_product ht hs)

theorem pass_sheet (z : WideJob p d b) (v : Request) (β i : ℕ) (e : AtScale z v β i) :
    sheetSize z v β ≤ (z.val.n+2)^(Input.exponent b.C b.D+7) := by
  have h : blockCount z v β ≤ (z.val.n+2)^2 := e.count.trans (pass_samples z v)
  exact pass_product (pass_fields z).1 (pass_product h (pass_columns z v))

omit [Fact p.Prime] in
theorem pass_cells (z : WideJob p d b) (v : Request) (J : ℕ)
    (hJ : J ≤ (z.val.n+2)^5) (hg : v.groups ≤ (z.val.n+2)^(Input.exponent b.C b.D)) :
    cells z v J ≤ (z.val.n+2)^(3*(Input.exponent b.C b.D)+5) := by
  have h := pass_fields z
  have hh := pass_product (pass_product hJ hg) (pass_product h.1 h.2.1)
  change J*v.groups*(points z*rankAt z) ≤ _
  exact hh.trans (Nat.pow_le_pow_right (by omega) (by omega))

end
end BSV2.RAM.GridRun.Job.WideJob

