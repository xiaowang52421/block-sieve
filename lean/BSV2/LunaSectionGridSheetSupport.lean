import BSV2.LunaSectionGridSheetReverse

/-! Signed score concentration bounds the two directions of the sheet. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open Grid.Clock.Mirror (weights)
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {z : WideJob p d b} {v : Request} {β i : ℕ}

theorem centered (z : WideJob p d b) (v : Request) :
    SparseCount.Balanced (scores z v) :=
  SparseCount.signed_balanced _ (Grid.Score.centered _) _

theorem AtScale.small (e : AtScale z v β i) :
    (enabled z v β i).card * blockCount z v β ≤ 2*points z := by
  have h := SparseCount.assigned_le (scores z v) (centered z v)
    (height_lt z.val.n).le β e.pos
  have h₁ := SparseCount.thin_linear (H_pos _) (by decide : 1 ≤ 500) h
  have h₂ : axes z/2^i ≤ 2*H z.val.n := (Nat.div_le_self ..).trans (axes_le z)
  unfold enabled blockCount
  rw [card_map,e.width]
  apply Nat.le_of_mul_le_mul_right _ (H_pos z.val.n)
  exact h₁.trans ((Nat.mul_le_mul_right (points z) h₂).trans_eq (by ring))

theorem mix_estimate {N K R A G U C : ℕ}
    (hm : A*K*R ≤ 2*N*C) (hk : K≤C) :
    Mixer.fee N K R G U A ≤ 3*(C*G*(N*U)) := by
  calc
    _ = (A*K*R+K*N)*G*U := by unfold Mixer.fee; ring
    _ ≤ (2*N*C+C*N)*G*U := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.add_le_add hm (Nat.mul_le_mul_right _ hk)))
    _ = _ := by ring

end
end BSV2.RAM.GridRun.Job.WideJob