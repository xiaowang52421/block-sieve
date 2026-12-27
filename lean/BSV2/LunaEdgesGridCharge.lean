import BSV2.GridRunFrame
import BSV2.RAMWarmAbsorb

/-! Charge preparation to an arbitrary fixed power of the block height. -/
namespace BSV2.RAM.GridRun.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Filter Supply
noncomputable section

variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {f : X → Job p d b}

theorem setup_below (x : Job p d b) {k h : ℕ} (he : limit x.n^(k+h) ≤ padding x.n) :
    x.P.N*limit x.n^k ≤ x.cold h := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (H_pos x.n))).mpr
  change (x.P.N * limit x.n^k) * H x.n^h ≤ x.P.N*x.P.r
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    limit x.n^k * H x.n^h ≤ limit x.n^k * limit x.n^h :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (limit_height x.n) h)
    _ = limit x.n^(k+h) := (pow_add ..).symm
    _ ≤ x.P.r := he.trans x.size.many

theorem charge_setup {R : X → ℕ} {P : X → Mem → Prop} (h k : ℕ)
    (q : Work Γ R P)
    (hr : ∀ y, R y ≤ 3*((f y).P.N*limit (f y).n^k)) :
    Work Γ (fun y => (f y).cold h) P := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (limit_absorb (k+h))
  apply q.cost (.const (3*((B+2)^b.C*(B+2)^k)+3))
  intro y
  have e := hr y
  by_cases hy : B ≤ (f y).n
  · have u := setup_below (f y) (hB _ hy)
    exact le_trans (by omega : R y+1 ≤ ((f y).cold h+1)*3)
      (Nat.mul_le_mul_left _ (Nat.le_add_left ..))
  have a : (f y).P.N ≤ (B+2)^b.C :=
    (f y).size.extent.trans (Nat.pow_le_pow_left (by omega : (f y).n+2 ≤ B+2) _)
  have c : limit (f y).n ≤ B+2 := (f y).size.room.trans (Nat.add_le_add_right (Nat.le_of_lt (Nat.lt_of_not_ge hy)) 2)
  have e' := e.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul a (Nat.pow_le_pow_left c k)))
  exact (by omega : R y+1 ≤ 3*((B+2)^b.C*(B+2)^k)+3).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

namespace WideJob

theorem scalar {R : X → Mem → Prop} (u : X → WideJob p d b) (h k : ℕ)
    (q : Work Γ (fun y => limit (u y).val.n^k) R) :
    Work Γ (fun y => (u y).val.cold h) R := by
  refine charge_setup (f:=fun y => (u y).val) h k q ?_
  exact fun y => (Nat.le_mul_of_pos_left _ (positive (u y))).trans
    (Nat.le_mul_of_pos_left _ (by decide))

end WideJob
end
end BSV2.RAM.GridRun.Job

