import BSV2.LambdaScope

/-! The table size and the per-word control both fit powers of H e L. This estimate contains no term depending on the number of interpolation slots. -/
namespace BSV2.RAM.Gen.LambdaTable
open Appendix.Gen.Emit Supply Cost Filter
variable {p n L S d : ℕ}

variable [Fact p.Prime]
noncomputable section

def localSize (p n : ℕ) [Fact p.Prime] := H n * Seed.rank p (parameter n) * parameter n

theorem local_factors (x : Request p) :
    2 ≤ localSize p x.n ∧ Seed.rank p (parameter x.n) ≤ localSize p x.n ∧
    baseCost x.n ≤ localSize p x.n ^ 4 := by
  have hh : 2 ≤ H x.n := by
    have hm := x.ok.resolution.1.trans x.ok.resolution.2.1
    have ha := Nat.le_log_of_pow_le (by decide : 1<2)
      ((by decide : 2^1 ≤ 32).trans hm)
    exact Nat.succ_le_succ ha
  have hl := x.ok.smooth.1
  have hr := (Seed.rank_bounds (p:=p) hl).1
  have hc : 2 ≤ localSize p x.n :=
    (hh.trans (Nat.le_mul_of_pos_right _ hr)).trans (Nat.le_mul_of_pos_right _ hl)
  refine ⟨hc,(Nat.le_mul_of_pos_left _ (H_pos x.n)).trans (Nat.le_mul_of_pos_right _ hl),?_⟩
  calc
    _ ≤ (3*H x.n)*(2*parameter x.n) := Nat.mul_le_mul (by omega) (by omega)
    _ = 6*(H x.n*1*parameter x.n) := by ring
    _ ≤ localSize p x.n^3*localSize p x.n := Nat.mul_le_mul
      ((by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_left hc 3))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr))
    _ = _ := (pow_succ _ _).symm

theorem size (x : Request p) (d : ℕ) :
    weightSize p d x.n (parameter x.n) x.S + 1 ≤
      Seed.period x.n p (parameter x.n) x.S * localSize p x.n ^ 15 := by
  obtain ⟨h,e,_⟩ := local_factors x
  let N := Seed.period x.n p (parameter x.n) x.S
  let R := localSize p x.n
  have hg : groups p d x.n (parameter x.n) x.S ≤ N := chunks_bound (Boundary.lanes_pos ..)
  have hN : 0 < N := x.ok.length.1
  have hc : 12006 ≤ R^14 := (by decide : 12006 ≤ 2^14).trans (Nat.pow_le_pow_left h _)
  calc
    _ ≤ N*12005*R+N*R := Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right _ hg) e)
      (Nat.mul_pos hN (by omega : 0 < localSize p x.n))
    _ = N*(12006*R) := by ring
    _ ≤ N*(R^14*R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = _ := by rw [← pow_succ]

theorem emit (p d : ℕ) [Fact p.Prime] :
    ∃ (cmd : Cmd) (k : ℕ), ∀ x : Request p, ∃ w,
      Cmd.Runs 0 (push (registers x.n x.S) 0) ((x.n+2)^k)
        (Seed.period x.n p (parameter x.n) x.S*localSize p x.n^(15+4*k)) w cmd ∧
      ArrayAt w 0 (weightSize p d x.n (parameter x.n) x.S) (weights x.ok d) := by
  have h := setup p
  have hw := h.weights d (calc_height p) (short_height p) (span p _)
  have hu := h.weightSize d (calc_height p) (short_height p)
  obtain ⟨q,k,hq⟩ := hw.longRun hu
  refine ⟨q,k,fun x => ?_⟩
  obtain ⟨w,hc,_,hw⟩ := hq x
  refine ⟨w,hc.mono ?_,hw⟩
  rw [pow_add,pow_mul,← Nat.mul_assoc]
  exact Nat.mul_le_mul (size x d) (Nat.pow_le_pow_left (local_factors x).2.2 _)

end

end BSV2.RAM.Gen.LambdaTable
