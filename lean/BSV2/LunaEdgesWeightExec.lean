import BSV2.LunaEdgesWeightRun

namespace BSV2.RAM.Gen.Case
open Appendix.Gen.Emit Cost Supply Filter
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem fine_le_limit (x : Case p) : fine x ≤ (BSV2.RAM.limit x.n)^3 := by
  have hl : x.L+1 ≤ BSV2.RAM.limit x.n := x.ok.smooth.2.2
  have hh : H x.n < BSV2.RAM.limit x.n := (height_lt _).trans_le
    (Nat.pow_le_pow_right (by decide) (ell_linear _ (by decide : 1 ≤ 3)))
  have hp : 2 ≤ BSV2.RAM.limit x.n := by have := H_pos x.n; omega
  have hh' : H x.n+2 ≤ (BSV2.RAM.limit x.n)^2 := by nlinarith
  calc
    fine x = (H x.n+2)*(x.L+1) := rfl
    _ ≤ (BSV2.RAM.limit x.n)^2 * BSV2.RAM.limit x.n := Nat.mul_le_mul hh' hl
    _ = _ := by ring

theorem fine_time (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Case p, x.n=n → x.N*(fine x)^k ≤ n.sqrt := by
  filter_upwards [limit_absorb (3*k)] with n hn
  intro x hx
  subst n
  calc
    _ ≤ x.N*((BSV2.RAM.limit x.n)^3)^k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (fine_le_limit x) _)
    _ = (BSV2.RAM.limit x.n)^(3*k)*x.N := by rw [← pow_mul]; ring
    _ ≤ padding x.n*x.N := Nat.mul_le_mul_right _ hn
    _ ≤ x.n.sqrt := x.fits.trans x.ok.resolution.2.1

theorem fine_weight_exec (p d : ℕ) [Fact p.Prime] :
    ∃ (c : Cmd) (k : ℕ), ∀ x : Case p, ∀ B, (x.n+2)^(k+50) ≤ B → ∃ w,
      Cmd.Runs x.m (AtResolution.context x.s (x.a x.n) x.n x.S) B (x.N*(fine x)^(k+2)) w c ∧
      Keeps (Recovery.block x.n 9) (x.N*(fine x)^(k+2)) x.m w ∧
      ArrayAt w (Recovery.block x.n 9) (weightSize p d x.n x.L x.S) (weights x.ok d) := by
  obtain ⟨c,k,hc⟩ := fine_weight_run p d
  refine ⟨.save (.reg 21) c,k,fun x B hb => ?_⟩
  have h50 := (Nat.pow_le_pow_right (by omega : 0 < x.n+2)
    (show 50 ≤ k+50 by omega)).trans hb
  have hk := (Nat.pow_le_pow_right (by omega : 0 < x.n+2)
    (show k ≤ k+50 by omega)).trans hb
  have hblock := (Recovery.block_mono x.n (by decide : 9 ≤ 14)).trans
    (Recovery.blocks_fit h50)
  have R := Expr.slot_ok x.m _ (x.block_reg 9) hblock
  obtain ⟨w,W,hw,hf⟩ := hc x
  have W' := W.expand hk
  have ht : 1+(1+x.N*(fine x)^k) ≤ x.N*(fine x)^(k+2) := by
    have hp : 0 < x.N*(fine x)^k :=
      Nat.mul_pos x.npos (pow_pos (by have := fine_two x; omega) _)
    have h3 : 3 ≤ (fine x)^2 := by have := fine_two x; nlinarith
    calc
      _ ≤ (x.N*(fine x)^k)*3 := by omega
      _ ≤ (x.N*(fine x)^k)*(fine x)^2 := Nat.mul_le_mul_left _ h3
      _ = _ := by rw [pow_add]; ring
  exact ⟨w,(Cmd.save_ok R W').mono ht,hw.subset le_rfl
    (Nat.add_le_add_left (by omega : x.N*(fine x)^k ≤ x.N*(fine x)^(k+2)) _),hf⟩

end BSV2.RAM.Gen.Case




namespace BSV2.RAM.Gen.Case
open Cost
variable {p : ℕ} [Fact p.Prime]

theorem fine_le_HEL (x : Case p) :
    fine x ≤ 6 * H x.n * Seed.rank p x.L * x.L := by
  have hh := H_pos x.n
  have hl : 0 < x.L := x.ok.smooth.1
  have he : 0 < Seed.rank p x.L := (Seed.rank_bounds (p:=p) hl).1
  calc
    fine x = (H x.n+2)*(x.L+1) := rfl
    _ ≤ (3*H x.n)*(2*x.L) := Nat.mul_le_mul (by omega) (by omega)
    _ = (6*H x.n*1)*x.L := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega : 1 ≤ Seed.rank p x.L))

theorem fine_cost_le_HEL (x : Case p) (k : ℕ) :
    x.N*(fine x)^k ≤ x.N*(6*H x.n*Seed.rank p x.L*x.L)^k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (fine_le_HEL x) _)

end BSV2.RAM.Gen.Case

