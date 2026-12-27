import BSV2.RAMPassSpace
import BSV2.RAMPlateLayout
import BSV2.RAMSheetReserve

/-! Polynomial bounds for the pieces of a complete scale workspace. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]

private theorem luna_product {x y t i j : ℕ} (hx : x ≤ t^i) (hy : y ≤ t^j) :
    x*y ≤ t^(i+j) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

private theorem luna_linear (n : ℕ) : 33*n ≤ (n+2)^7 := by
  calc
    33*n ≤ (n+2)^6*(n+2) :=
      Nat.mul_le_mul ((by decide : 33 ≤ 2^6).trans (Nat.pow_le_pow_left (by omega) 6)) (by omega)
    _ = (n+2)^7 := (pow_succ ..).symm

private theorem luna_fields (z : WideJob p d b) :
    points z ≤ (z.val.n+2)^7 ∧ rankAt z ≤ (z.val.n+2)^7 ∧
      z.val.P.r ≤ (z.val.n+2)^7 := by
  have h := RowMem.fields (z.val.ok.design d).lengthHi
  have hs := (Nat.mul_le_mul_left 33 z.val.size_le).trans (luna_linear z.val.n)
  exact ⟨by rw [number]; exact h.2.2.trans hs,
    (rank_shift z).symm.le.trans (h.1.trans hs),h.2.1.trans hs⟩

private theorem luna_samples (z : WideJob p d b) (v : Request) :
    samples z v ≤ (z.val.n+2)^2 := by
  have h := (axes_le z).trans (Nat.mul_le_mul_left 2 z.val.height_bound)
  exact (Nat.div_le_self ..).trans (h.trans (by nlinarith))

private theorem luna_aux (z : WideJob p d b) (v : Request) :
    aux z v ≤ (z.val.n+2)^3 := by
  have he : ell z.val.n ≤ z.val.n+2 :=
    (RAM.ell_le_height _).trans (by have := z.val.height_bound; omega)
  have ht : 4 ≤ (z.val.n+2)^2 :=
    (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left (by omega) 2)
  calc
    aux z v ≤ 4*ell z.val.n := (sample_size z v).1
    _ ≤ (z.val.n+2)^2*(z.val.n+2) := Nat.mul_le_mul ht he
    _ = (z.val.n+2)^3 := (pow_succ ..).symm

private theorem luna_groups (z : WideJob p d b) (v : Request) (β : ℕ) :
    groupCount z (blockCount z v β) ≤ (z.val.n+2)^8 := by
  have hk : 0 < blockCount z v β := SparseCount.need_pos ..
  have h : groupCount z (blockCount z v β) ≤ z.val.P.r+1 :=
    (Boundary.chunks_le _ (Nat.mul_pos hk (shape.pos z.val))).trans
      (Nat.add_le_add_right (Nat.div_le_self ..) 1)
  have hr := (luna_fields z).2.2
  have hp : 0 < (z.val.n+2)^7 := by positivity
  calc
    _ ≤ z.val.P.r+1 := h
    _ ≤ (z.val.n+2)^7+(z.val.n+2)^7 := Nat.add_le_add hr hp
    _ = (z.val.n+2)^7*2 := by ring
    _ ≤ (z.val.n+2)^7*(z.val.n+2) := Nat.mul_le_mul_left _ (by omega)
    _ = (z.val.n+2)^8 := (pow_succ ..).symm


private theorem luna_length (z : WideJob p d b) (v : Request) :
    BSV2.RAM.Hankel.length (aux z v) (samples z v) ≤ (z.val.n+2)^12 := by
  have ht : 2 ≤ (z.val.n+2)^1 := by simp
  have hu := luna_aux z v
  have hs := luna_samples z v
  have hcube : aux z v * (aux z v * aux z v) ≤ (z.val.n+2)^9 :=
    luna_product hu (luna_product hu hu)
  exact luna_product hcube (luna_product ht hs)

theorem luna_aux_bound {z : WideJob p d b} {v : Request} {β i : ℕ}
    (_e : AtScale z v β i) (hg : v.groups = groupCount z (blockCount z v β)) :
    aux z v * v.groups ≤ (z.val.n+2)^32 := by
  have h := luna_product (luna_aux z v) (luna_groups z v β)
  rw [← hg] at h
  exact h.trans (Nat.pow_le_pow_right (by omega) (by decide : 3+8 ≤ 32))

private theorem luna_three {x y : ℕ} (h : 3*x ≤ y) : x+x+x ≤ y := by omega

private theorem luna_finish {a l s b q t : ℕ} (hl : l+l+l ≤ t) (hs : s ≤ t)
    (hb : b ≤ t) (hq : q ≤ t) (ht : 3 ≤ t) :
    a+1+1+1+l+l+l+s+b+q ≤ a+5*t := by omega

set_option maxHeartbeats 600000 in
theorem luna_past_bound {z : WideJob p d b} {v : Request} {β i : ℕ}
    (e : AtScale z v β i) (hg : v.groups = groupCount z (blockCount z v β)) (a : ℕ) :
    past z v β a ≤ a + (z.val.n+2)^32 := by
  let t := z.val.n+2
  have ht : 2 ≤ t := by dsimp [t]; omega
  have hp : points z ≤ t^7 := (luna_fields z).1
  have hr : rankAt z ≤ t^7 := (luna_fields z).2.1
  have hs : samples z v ≤ t^2 := luna_samples z v
  have hu : aux z v ≤ t^3 := luna_aux z v
  have hgroups : v.groups ≤ t^8 := hg.le.trans (luna_groups z v β)
  have hcol : columns z v ≤ t^5 := luna_product hs hu
  have hcells : (columns z v * v.groups) * (points z * rankAt z) ≤ t^27 := by
    calc
      _ ≤ (t^5*t^8)*(t^7*t^7) :=
        Nat.mul_le_mul (Nat.mul_le_mul hcol hgroups) (Nat.mul_le_mul hp hr)
      _ = _ := by simp only [← pow_add]
  have hblock : (blockCount z v β * v.groups) * (points z * rankAt z) ≤ t^27 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e.columns_le)).trans hcells
  have hsheet : z.val.P.N * (blockCount z v β * columns z v) ≤ t^14 := by
    rw [← number z]
    calc
      _ ≤ t^7*(t^2*t^5) := Nat.mul_le_mul hp (Nat.mul_le_mul (e.count.trans hs) hcol)
      _ = _ := by simp only [← pow_add]
  have hlen : BSV2.RAM.Hankel.length (aux z v) (samples z v) ≤ t^12 := luna_length z v
  have hthree : 3 ≤ t^2 := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left ht 2)
  have hbank : BSV2.RAM.Hankel.length (aux z v) (samples z v) +
      BSV2.RAM.Hankel.length (aux z v) (samples z v) +
      BSV2.RAM.Hankel.length (aux z v) (samples z v) ≤ t^27 := by
    have h := (luna_product hthree hlen).trans
      (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 2+12 ≤ 27))
    exact luna_three h
  have hsheet' := hsheet.trans (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 14 ≤ 27))
  have hconst : 3 ≤ t^27 := (by decide : 3 ≤ 2^27).trans (Nat.pow_le_pow_left ht 27)
  have htotal : 5*t^27 ≤ t^32 := by
    have h : 5 ≤ t^5 := (by decide : 5 ≤ 2^5).trans (Nat.pow_le_pow_left ht 5)
    exact (Nat.mul_le_mul_right _ h).trans_eq (by rw [← pow_add])
  unfold past stackAt trayAt sheetAt endBank bankAt BSV2.RAM.Hankel.edge
    sheetSize spanSize cells
  exact (luna_finish hbank hsheet' hblock hcells hconst).trans (Nat.add_le_add_left htotal a)
theorem luna_fits_pass {z : WideJob p d b} {v : Request} {β i a c : ℕ}
    (e : AtScale z v β i) (hg : v.groups = groupCount z (blockCount z v β))
    (ha : baseAt z ≤ a) (hc : a ≤ (z.val.n+2)^c)
    (ho : v.origin = a + (z.val.n+2)^32) (ht : v.ref < clockAt z) :
    FitsPass (max c 32 + 1) z v β a := by
  have ht' : 0 < z.val.n+2 := by omega
  have hc' := hc.trans (Nat.pow_le_pow_right ht' (le_max_left c 32))
  have hp : (z.val.n+2)^32 ≤ (z.val.n+2)^(max c 32) :=
    Nat.pow_le_pow_right ht' (le_max_right ..)
  refine ⟨ha,(luna_past_bound e hg a).trans_eq ho.symm,?_,ht,?_,?_⟩
  · rw [ho, pow_succ (z.val.n+2) (max c 32)]
    calc
      _ ≤ (z.val.n+2)^(max c 32) + (z.val.n+2)^(max c 32) := Nat.add_le_add hc' hp
      _ = (z.val.n+2)^(max c 32)*2 := by ring
      _ ≤ (z.val.n+2)^(max c 32)*(z.val.n+2) := Nat.mul_le_mul_left _ (by omega)
  · rw [hg]
    exact group_pos z (show 0 < blockCount z v β from SparseCount.need_pos ..)
  exact (luna_aux_bound e hg).trans (Nat.pow_le_pow_right ht' (by omega))

end
end BSV2.RAM.Main.Job.WideJob







