import BSV2.LunaSpaceGridPassBounds
import BSV2.LunaSectionGridCapacity

/-! A complete pass fits in a polynomially bounded origin. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
variable {z : WideJob p d b} {v : Request} {β i : ℕ}
noncomputable section

structure FitsPass (c : ℕ) (z : WideJob p d b) (v : Request) (β a : ℕ) : Prop where
  start : baseAt z ≤ a
  space : past z v β a ≤ v.origin
  cap : v.origin ≤ (z.val.n+2)^c
  tick : v.ref < clockAt z
  groups : 0 < v.groups
  limit : aux z v * v.groups ≤ (z.val.n+2)^c

set_option maxHeartbeats 600000 in
theorem past_bound (e : AtScale z v β i)
    (hg : v.groups = groupCount z (blockCount z v β)) (a : ℕ) :
    past z v β a ≤ a + (z.val.n+2)^(passExponent b) := by
  let M := z.val.n+2
  let s := Input.exponent b.C b.D
  let T := M^(3*s+12)
  have hM : 2 ≤ M := by dsimp [M]; omega
  have hpos : 0 < M := by omega
  have hT : 0 < T := Nat.pow_pos hpos
  have hs : 2 ≤ s := le_max_right ..
  have hlen : BSV2.RAM.Hankel.length (aux z v) (samples z v) ≤ T :=
    (pass_length z v).trans (Nat.pow_le_pow_right hpos (by omega))
  have hsheet : sheetSize z v β ≤ T :=
    (pass_sheet z v β i e).trans (Nat.pow_le_pow_right hpos (by omega))
  have hgroups : v.groups ≤ M^s := hg.le.trans (pass_groups z v β)
  have hcols : columns z v ≤ M^5 := pass_columns z v
  have hblocks : blockCount z v β ≤ M^5 := e.count.trans ((pass_samples z v).trans
    (Nat.pow_le_pow_right hpos (by decide : 2 ≤ 5)))
  have hc₁ : cells z v (blockCount z v β) ≤ T :=
    (pass_cells z v _ hblocks hgroups).trans (Nat.pow_le_pow_right hpos (by omega))
  have hc₂ : cells z v (columns z v) ≤ T :=
    (pass_cells z v _ hcols hgroups).trans (Nat.pow_le_pow_right hpos (by omega))
  have h9 : 9*T ≤ M^(3*s+32) := by
    calc
      9*T ≤ M^4*T := Nat.mul_le_mul_right _
        ((by decide : 9 ≤ 2^4).trans (Nat.pow_le_pow_left hM 4))
      _ = M^(3*s+16) := by dsimp [T]; rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right hpos (by omega)
  change past z v β a ≤ a + M^(3*s+32)
  unfold past stackAt trayAt sheetAt endBank bankAt BSV2.RAM.Hankel.edge
  have hh : a+1+1+1+BSV2.RAM.Hankel.length (aux z v) (samples z v)+
      BSV2.RAM.Hankel.length (aux z v) (samples z v)+
      BSV2.RAM.Hankel.length (aux z v) (samples z v)+sheetSize z v β+
      cells z v (blockCount z v β)+cells z v (columns z v) ≤ a+9*T := by omega
  exact hh.trans (Nat.add_le_add_left h9 _)

omit [Fact p.Prime] in
theorem pass_groups_pos : 0 < groupCount z (blockCount z v β) := by
  have h : 0 < blockCount z v β * z.val.lanes :=
    Nat.mul_pos (SparseCount.need_pos ..) (Boundary.lanes_pos ..)
  exact Nat.pos_of_mul_pos_right (z.val.many.trans_le (Boundary.chunk_cover _ h))

set_option maxHeartbeats 600000 in
theorem fits_pass (e : AtScale z v β i) (hg : v.groups = groupCount z (blockCount z v β))
    {a c : ℕ} (ha : baseAt z ≤ a) (hc : a ≤ (z.val.n+2)^c)
    (ho : v.origin = a + (z.val.n+2)^(passExponent b)) (ht : v.ref < clockAt z) :
    FitsPass (max c (passExponent b)+1) z v β a := by
  have hpos : 0 < z.val.n+2 := by omega
  have hc' := hc.trans (Nat.pow_le_pow_right hpos (le_max_left c (passExponent b)))
  have hp : (z.val.n+2)^(passExponent b) ≤ (z.val.n+2)^(max c (passExponent b)) :=
    Nat.pow_le_pow_right hpos (le_max_right ..)
  refine ⟨ha,(past_bound e hg a).trans_eq ho.symm,?_,ht,?_,?_⟩
  · rw [ho, pow_succ (z.val.n+2) (max c (passExponent b))]
    calc
      _ ≤ (z.val.n+2)^(max c (passExponent b)) + (z.val.n+2)^(max c (passExponent b)) :=
        Nat.add_le_add hc' hp
      _ = (z.val.n+2)^(max c (passExponent b))*2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · rw [hg]
    exact pass_groups_pos
  · have hu := pass_aux z v
    have hh : v.groups ≤ (z.val.n+2)^(Input.exponent b.C b.D) :=
      hg.le.trans (pass_groups z v β)
    have h : aux z v * v.groups ≤ (z.val.n+2)^(3 + Input.exponent b.C b.D) := by
      rw [pow_add]
      exact Nat.mul_le_mul hu hh
    exact h.trans (Nat.pow_le_pow_right hpos (by unfold passExponent; omega))

omit [Fact p.Prime] in
theorem Capacity.raise {K : Kernel (p^(d+1))} {c c' h : ℕ}
    (hc : Capacity K c h z) (hh : c ≤ c') : Capacity K c' h z := by
  have hp : 0 < z.val.n+2 := by omega
  have he := Nat.pow_le_pow_right hp hh
  exact ⟨hc.ready,hc.size.trans he,hc.ticks.trans he,hc.level.trans he,hc.time,
    hc.length,hc.cache,hc.paid,hc.positive.trans_le hh⟩

theorem fits_capacity {K : Kernel (p^(d+1))} {h c : ℕ}
    (hc : Capacity K c h z) (e : AtScale z v β i)
    (hg : v.groups = groupCount z (blockCount z v β))
    {a r : ℕ} (ha : baseAt z ≤ a) (hr : a ≤ (z.val.n+2)^r)
    (ho : v.origin = a + (z.val.n+2)^(passExponent b)) (ht : v.ref < clockAt z) :
    Capacity K (max (max c r) (passExponent b)+1) h z ∧
      FitsPass (max (max c r) (passExponent b)+1) z v β a := by
  refine ⟨hc.raise (by omega),?_⟩
  exact fits_pass e hg ha (hr.trans (Nat.pow_le_pow_right (by omega) (le_max_right c r))) ho ht

end
end BSV2.RAM.GridRun.Job.WideJob

