import BSV2.RAMWarmStripe
import BSV2.RAMLongSetup

/-! The full address table and every fixed number of scalar passes can be
charged to S divided by an arbitrary fixed power of H. The finite initial range
is paid by one absolute multiplier in Work. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section

open Filter Supply

def cold (h : ℕ) (x : Job p d b) := x.S / H x.n^h

theorem setup_below (x : Job p d b) {k h : ℕ} (he : limit x.n^(k+h) ≤ padding x.n) :
    x.P.N*limit x.n^k ≤ x.cold h := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (H_pos x.n))).mpr
  rw [Nat.mul_assoc,Nat.mul_comm x.P.N]
  refine (Nat.mul_le_mul_right _ ?_).trans x.design.padOK
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (limit_height x.n) h)) ?_
  rw [← pow_add]
  exact he.trans (Nat.le_mul_of_pos_right _ x.P.rankPos)

theorem setup_upper (x : Job p d b) : x.P.N ≤ x.n := by
  have a : 0<padding x.n*x.U := Nat.mul_pos (Nat.pow_pos (by decide)) x.rank_pos
  exact (Nat.le_mul_of_pos_left _ a).trans (x.design.padOK.trans x.size_le)

theorem charge_setup {R : X → ℕ} {P : X → Mem → Prop} (h k : ℕ)
    (q : Work Γ R P)
    (hr : ∀ y, R y ≤ 3*((f y).P.N*limit (f y).n^k)) :
    Work Γ (fun y => (f y).cold h) P := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (limit_absorb (k+h))
  apply q.cost (.const (3*(B*B^k)+3))
  intro y
  have e := hr y
  by_cases hy : B≤(f y).n
  · have u := setup_below (f y) (hB _ hy)
    exact le_trans (by omega : R y+1 ≤ ((f y).cold h+1)*3)
      (Nat.mul_le_mul_left _ (Nat.le_add_left ..))
  have a := ((f y).setup_upper).trans (not_le.mp hy).le
  have b := (limit_small _).trans ((f y).toCase.pad_le.trans
    ((f y).size_le.trans (not_le.mp hy).le))
  have e' := e.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul a (Nat.pow_le_pow_left b k)))
  exact (by omega : R y+1 ≤ 3*(B*B^k)+3).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end

end BSV2.RAM.Main.Job
