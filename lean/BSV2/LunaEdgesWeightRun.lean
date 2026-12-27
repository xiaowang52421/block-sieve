import BSV2.LunaEdgesWeight

namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Cost Supply Filter
open Recovery (block context)

namespace Case
variable {p : ℕ} [Fact p.Prime]

theorem fine_weightSize_le (x : Case p) (d : ℕ) :
    weightSize p d x.n x.L x.S ≤ x.N * (fine x)^20 := by
  have hg : groups p d x.n x.L x.S ≤ x.N := chunks_bound (Boundary.lanes_pos ..)
  have hr : Seed.rank p x.L ≤ 18*(x.L+1)^2 := (Seed.rank_bounds x.ok.smooth.1).2
  have hc : 12005*18 ≤ (fine x)^18 :=
    (by decide : 12005*18 ≤ 2^18) |>.trans (Nat.pow_le_pow_left (fine_two x) _)
  calc
    _ = (groups p d x.n x.L x.S * 12005) * Seed.rank p x.L := rfl
    _ ≤ (x.N*12005)*(18*(x.L+1)^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hg) hr
    _ = x.N * ((12005*18)*((x.L+1)^2)) := by ring
    _ ≤ x.N * ((fine x)^18*(fine x)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hc (Nat.pow_le_pow_left (fine_L x) _))
    _ = _ := by rw [← pow_add]

theorem fine_weightSize_succ (x : Case p) (d : ℕ) :
    weightSize p d x.n x.L x.S + 1 ≤ x.N * (fine x)^21 := by
  have hp : 0 < x.N * (fine x)^20 :=
    Nat.mul_pos x.npos (pow_pos (by have := fine_two x; omega) _)
  calc
    _ ≤ x.N * (fine x)^20 + x.N * (fine x)^20 :=
      Nat.add_le_add (fine_weightSize_le x d) hp
    _ = (x.N * (fine x)^20)*2 := by ring
    _ ≤ (x.N * (fine x)^20)*(fine x) := Nat.mul_le_mul_left _ (fine_two x)
    _ = _ := by rw [pow_succ]; ring

theorem fine_weight_run (p d : ℕ) [Fact p.Prime] :
    ∃ (c : Cmd) (k : ℕ), ∀ x : Case p,
      Result (fineAddr p 9) x ((x.n+2)^k) (x.N * (fine x)^k) c
        (fun w => ArrayAt w (block x.n 9) (weightSize p d x.n x.L x.S)
          (weights x.ok d)) := by
  let h := fine_setup p 9
  have hw := h.weights d (fine_height p 9) (fine_small_height p 9) (fine_span p 9 _)
  have hu := h.weightSize d (fine_height p 9) (fine_small_height p 9)
  obtain ⟨c,k,H⟩ := hw.longRun hu
  refine ⟨c,k+21,fun x => (H x).mono ?_ ?_⟩
  · change (x.n+2)^k ≤ (x.n+2)^(k+21)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · change (weightSize p d x.n x.L x.S+1)*(fine x)^k ≤ x.N*(fine x)^(k+21)
    calc
      _ ≤ (x.N*(fine x)^21)*(fine x)^k :=
        Nat.mul_le_mul_right _ (fine_weightSize_succ x d)
      _ = _ := by rw [mul_assoc,← pow_add,Nat.add_comm 21 k]

end Case
end BSV2.RAM.Gen


