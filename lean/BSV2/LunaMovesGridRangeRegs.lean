import BSV2.LunaMovesGridRangeArithmetic
import BSV2.GridRunInput

/-! Bound the dimension registers and the remaining supplied argument registers. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Boundary Appendix.Gen.Emit Gen BSV2.RAM
noncomputable section
variable {p d C D : ℕ}

def registerWidth (C D : ℕ) := 3*C+D+10

private theorem frame_lt (s : Mem) (M : ℕ) (xs : List ℕ)
    (hs : ∀ i, s i < M) (hx : ∀ v ∈ xs, v < M) :
    ∀ i, BSV2.RAM.frame s xs i < M := by
  induction xs with
  | nil => exact hs
  | cons a xs ih =>
    intro i
    cases i with
    | zero => exact hx a (by simp)
    | succ i => exact ih (fun v hv => hx v (by simp [hv])) i

theorem input_regs_lt (x : Input p d) (hx : x.Size C D)
    (ha : ∀ i, x.args i < 2 ^ (registerWidth C D * H x.n)) [Fact p.Prime] :
    ∀ i, x.regs i < 2 ^ (registerWidth C D * H x.n) := by
  let h := H x.n
  let k := registerWidth C D
  have hh : 0 < h := by dsimp [h,H]; omega
  have hn : x.n < 2^(2*h) := Boundary.product_height rfl rfl
  have hp : 2 ≤ (2:ℕ)^(2*h) :=
    (show 2 = 2^1 by decide).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hn2 : x.n+2 ≤ 2^(3*h) := by
    calc
      x.n+2 ≤ 2^(2*h+1) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have he : ell x.n ≤ 2^h :=
    (ell_le_height _).trans (Nat.lt_two_pow_self)
  have he3 : ell x.n ^ 3 ≤ h :=
    (Nat.pow_le_pow_right (by unfold ell; omega) (by decide : 3 ≤ 8)).trans
      (Boundary.ell_power_le_height rfl (by have := hx.large; omega))
  have hnr : (x.n+2)^C ≤ 2^((3*C)*h) := by
    calc
      _ ≤ (2^(3*h))^C := Nat.pow_le_pow_left hn2 _
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have lift {v a : ℕ} (hv : v ≤ 2^(a*h)) (hA : a < k) : v < 2^(k*h) :=
    hv.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_right hA hh))
  have h3 : 3 < k := by dsimp [k,registerWidth]; omega
  have hc : 3*C < k := by dsimp [k,registerWidth]; omega
  have h7 : 7 < k := by dsimp [k,registerWidth]; omega
  have hD : D < k := by dsimp [k,registerWidth]; omega
  have h2 : 2 < k := by omega
  have h1 : 1 < k := by omega
  have liftH {v : ℕ} (hv : v ≤ 2^h) : v < 2^(k*h) :=
    lift (a:=1) (by simpa only [one_mul] using hv) h1
  have hn' : x.n < 2^(k*h) := lift (by omega : x.n ≤ 2^(3*h)) h3
  have hN : x.N < 2^(k*h) := lift (hx.extent.trans hnr) hc
  have hr : x.r < 2^(k*h) := lift (hx.groups.trans hnr) hc
  have hU : x.U < 2^(k*h) := lift
    (hx.rank.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 7 he3))) h7
  have hG : x.G < 2^(k*h) := lift
    (hx.axes.trans (Nat.lt_two_pow_self (n:=2*h)).le) h2
  have hF : x.F < 2^(k*h) := (hx.stride).trans_lt hN
  have ht : x.ticks < 2^(k*h) := lift (by
    have ht' : x.ticks ≤ ell x.n ^ D := (by omega : x.ticks ≤ 2*x.ticks) |>.trans hx.steps
    calc
      _ ≤ _ := ht'
      _ ≤ (2^h)^D := Nat.pow_le_pow_left he _
      _ = _ := by rw [← pow_mul]; congr 1; ring) hD
  have hh' : x.h < 2^(k*h) := liftH (hx.height.trans (Nat.lt_two_pow_self (n:=h)).le)
  have hH : H x.n < 2^(k*h) := liftH (Nat.lt_two_pow_self (n:=h)).le
  have he' : ell x.n < 2^(k*h) := liftH he
  have hl : x.lanes < 2^(k*h) := liftH
    ((lanes_height_all (p^(d+1)) x.n (Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt)).trans (Nat.lt_two_pow_self (n:=h)).le)
  have hpk : x.packs < 2^(k*h) :=
    (Row.chunk_le_self x.r (lanes_pos ..)).trans_lt hr
  apply frame_lt x.args _ _ ha
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption


theorem input_regs_word (x : Input p d) (hx : x.Size C D)
    (ha : ∀ i, x.args i < 2 ^ (registerWidth C D * H x.n)) [Fact p.Prime]
    {k : ℕ} (hk : registerWidth C D ≤ k) :
    ∀ i, x.regs i < 2 ^ RAM.wordBits x.n k := by
  intro i
  exact (input_regs_lt x hx ha i).trans_le
    (Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_right (H x.n) hk).trans (height_wordBits x.n k)))
end
end BSV2.RAM.GridRun.Job.WideJob




