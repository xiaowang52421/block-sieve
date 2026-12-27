import BSV2.DirectRun

/-! A single time bound over the entire union, including all exception
tests, parameter setup and room for the calling loop. -/
namespace BSV2.RAM.Packets
open Finset BSV2.Bundle
open Boundary (tau V regular exceptions scans scanWidth)
variable {n b v W : ℕ}

def packetFactor := 80000+ordinaryFactor*402703310
def packetTime (n W : ℕ) := packetFactor*W*ell n^9

theorem branch_sum (n W : ℕ) :
    (∑ v ∈ V n n.sqrt W,
      if v ∈ selected n W then ordinaryTime n v else exceptionalTime n v) =
    (∑ v ∈ selected n W, ordinaryTime n v) +
    (∑ v ∈ exceptions n n.sqrt W (H n) (ell n), exceptionalTime n v) := by
  have hl : selected n W ⊆ V n n.sqrt W := Boundary.regular_subset ..
  rw [← sum_sdiff hl,add_comm]
  congr 1
  · exact sum_congr rfl fun _ h => ite_eq_left h
  · exact sum_congr rfl fun _ h => ite_eq_right (mem_sdiff.mp h).2

theorem packet_sum (l : Large n b) (hw : n.sqrt ≤ W) :
    (∑ v ∈ V n n.sqrt W, (pointTime n W v+200)) ≤ packetTime n W := by
  have h₁ := ordinary_sum l hw
  have h₂ := exceptional_sum l hw
  have h₃ := Boundary.scans_le (n:=n) (H:=H n) (ell:=ell n) rfl rfl rfl
    (by have := l.size; omega) hw
  have hs : (∑ v ∈ V n n.sqrt W, (374+degree v*21)) ≤ 400*(48*W*ell n) := by
    apply le_trans _ (Nat.mul_le_mul_left 400 h₃)
    rw [scans,mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [scanWidth,sum_add_distrib,← card_eq_sum_ones,degree]
    omega
  have ht : W*ell n ≤ W*ell n^9 :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have hl : W ≤ W*ell n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  calc
    _ = (∑ v ∈ V n n.sqrt W, (374+degree v*21)) +
        ∑ v ∈ V n n.sqrt W,
        if v ∈ selected n W then ordinaryTime n v else exceptionalTime n v := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ => by unfold pointTime dispatchTime; omega
    _ ≤ _ := by
      rw [branch_sum]
      unfold selected packetTime packetFactor
      linarith only [hs,h₁,h₂,ht,hl,Nat.zero_le W]

end BSV2.RAM.Packets
