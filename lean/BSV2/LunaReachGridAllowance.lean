import BSV2.LunaReachGridAbsorb
import BSV2.LunaRateGridAllowance
import BSV2.LunaRateGridScan

/-! Absorb the fixed simulation overhead into the allowance at each row. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary BSV2.RAM.Gen BSV2.RAM BSV2.Appendix.Gen.Emit Filter Supply
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {R S : X → ℕ} {Q : X → Mem → Prop}

variable {F : Kernel (p^(d+1))} {rev : Bool} {j i : X → ℕ} [Fact p.Prime]

theorem visitsAt_work
    (hs : ∀ y, sparseJ (u y) (j y)) (hi : ∀ y, i y < (sectionProgram (u y)).length)
    (h : Scaled Γ (fun y => limit (u y).val.n)
      (fun y => visitsAt (u y) rev (j y) (i y)) Q) :
    Work Γ (fun y => allowanceAt F (u y) rev (j y) (i y)) Q := by
  refine grid_absorb_dispatch (u:=u) h (fun _ => Nat.le_add_right ..) ?_
  intro k
  filter_upwards [startSet_scanFee_layerUnit_eventually (b:=b) k] with n hn
  intro y hy
  have hil : i y < (ratePlans (u y)).length := by
    rw [ratePlans_length, ← sectionProgram_length]
    exact hi y
  have hk := hn F (u y) hy rev (j y) (hs y) (i y) hil
  have hm := hk.trans (Nat.le_ceil (4 * layerUnit F (u y) (j y)))
  unfold allowanceAt visitsAt frontier
  apply le_trans _ (Nat.le_add_left ..)
  exact_mod_cast hm

theorem SparseLayer.nextRowWork {base : X → ℕ}
    (L : SparseLayer Γ u F j) (hb : Frozen Γ base) (hi : Frozen Γ i)
    (hil : ∀ y, i y < (sectionProgram (u y)).length)
    (h : ∀ y, FlagRows (u y) rev (j y) (base y) (i y) (Γ.mem y)) :
    Work Γ (fun y => allowanceAt F (u y) rev (j y) (i y))
      (fun y w => Above (base y) (Γ.mem y) w ∧ FlagRows (u y) rev (j y) (base y) (i y+1) w) := by
  let : Fact (1<p^(d+1)) := ⟨Job.two p d⟩
  have q := L.nextRow hb hi hil h
  have ho y : scanFee (u y) (betaJ (u y) (j y)) (frontier (u y) rev (j y) (i y)) 0 ≤
      visitsAt (u y) rev (j y) (i y) := by
    unfold visitsAt scanFee
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have q' := q.mono ho
  exact visitsAt_work (F:=F) L.sparse hil q'

end
end BSV2.RAM.GridRun.Job.WideJob



