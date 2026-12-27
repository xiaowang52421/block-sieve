import BSV2.BoundaryTiles
import BSV2.ShortCostProgram

/-!
The same short-polynomial circuit is replayed once per batch and generated
only once per dyadic length.  Generation and replay have separate costs.
-/
namespace BSV2.Boundary
open Finset
variable {n m W H ell b lam C D i d : ℕ}

def replays (n m W H ell b : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ levels ell, ∑ _r ∈ range (rowBatches n m W H ell b i), f (2^i)

def generation (ell : ℕ) (g : ℕ → ℕ) : ℕ :=
  ∑ i ∈ levels ell, g (2^i)

def gateWork (n m W H ell b lam C : ℕ) (hl : lam=2 ∨ lam=3) : ℕ :=
  replays n m W H ell b (ShortCost.work lam C hl)

def gateBuild (ell lam C D : ℕ) (hl : lam=2 ∨ lam=3) : ℕ :=
  generation ell (ShortCost.generatorWork lam C D hl)

theorem replays_eq (n m W H ell b : ℕ) (f : ℕ → ℕ) :
    replays n m W H ell b f = ∑ i ∈ levels ell, rowBatches n m W H ell b i * f (2^i) := by
  simp [replays,smul_eq_mul]

theorem replays_le_gateWork (n m W H ell b C : ℕ) (hl : lam=2 ∨ lam=3)
    (f : ℕ → ℕ) (hbase : ∀ u, ShortCost.bits u ≤ 32 → f u ≤ C*u^2)
    (hstep : ∀ u, 32 < ShortCost.bits u →
       f u ≤ ShortCost.radix lam u * f (ShortCost.degree lam u) + C*u*ShortCost.bits u) :
    replays n m W H ell b f ≤ gateWork n m W H ell b lam C hl :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => ShortCost.le_work hl C f hbase hstep _

theorem generation_le_gateBuild (ell C D : ℕ) (hl : lam=2 ∨ lam=3)
    (g : ℕ → ℕ) (hbase : ∀ u, ShortCost.bits u ≤ 32 → g u ≤ C*(u+1)^D)
    (hstep : ∀ u, 32 < ShortCost.bits u →
       g u ≤ ShortCost.radix lam u * g (ShortCost.degree lam u) + C*(u+1)^D) :
    generation ell g ≤ gateBuild ell lam C D hl :=
  sum_le_sum fun _ _ => ShortCost.le_generatorWork hl C D g hbase hstep _

theorem gateBits_le (he : 1 ≤ ell) (hi : i ∈ levels ell) :
    ShortCost.bits (2^i) ≤ 34*ell := by
  have := mem_range.mp hi
  rw [ShortCost.bits,Nat.log_pow (by decide : 1 < 2)]
  omega

theorem gateAt_le (hl : lam=2 ∨ lam=3) (he : 1 ≤ ell)
    (hi : i ∈ levels ell) (C : ℕ) :
    ShortCost.work lam C hl (2^i) ≤ 2^i * (2^32*C*(34*ell)^32) := by
  refine (ShortCost.work_le hl C (2^i)).trans ?_
  rw [mul_comm (2^i), mul_right_comm (2^32*C) ((34*ell)^32) (2^i)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (gateBits_le he hi) 32)

def gateFactor (b C : ℕ) := volumeFactor b * (2^32*C*34^32)

theorem gateWork_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell) (hw : m ≤ W)
    (hb : 2 ≤ b) (hl : lam=2 ∨ lam=3) (C : ℕ) :
    gateWork n m W H ell b lam C hl ≤ gateFactor b C * W * ell^34 := by
  rw [gateWork,replays_eq]
  calc
    _ ≤ ∑ i ∈ levels ell, rowBatches n m W H ell b i * 2^i * (2^32*C*(34*ell)^32) := by
      refine sum_le_sum fun i hi => ?_
      rw [mul_assoc _ (2^i)]
      exact Nat.mul_le_mul_left _ (gateAt_le hl (by omega) hi C)
    _ ≤ volumeFactor b*W*ell^2*(2^32*C*(34*ell)^32) := by
      rw [← sum_mul]
      exact Nat.mul_le_mul_right _ (batched_volume_le hm hH hell he hw hb)
    _ = _ := by unfold gateFactor; ring

theorem gateExponent_le (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell)
    (hi : i ∈ levels ell) (hd : d ≤ ell) : (i+1)*d ≤ H/4 := by
  have hi' : i+1 ≤ 34*ell := by have := mem_range.mp hi; omega
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  calc
    _ ≤ 34*ell*ell*4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hi' hd)
    _ = 136*ell^2 := by ring
    _ ≤ ell^6*ell^2 :=
      Nat.mul_le_mul_right _ ((by decide : 136 ≤ (64:ℕ)^6).trans (Nat.pow_le_pow_left he 6))
    _ = ell^8 := (pow_add ell 6 2).symm
    _ ≤ _ := ell_power_le_height hell he

theorem gatePower_le (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell)
    (hi : i ∈ levels ell) (hd : d ≤ ell) : (2^i+1)^d ≤ 2^(H/4) := by
  have hp : 0 < (2:ℕ)^i := by positivity
  calc
    _ ≤ (2^(i+1))^d := Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
    _ = 2^((i+1)*d) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (gateExponent_le hell he hi hd)

theorem gateBuild_le (hH : H = Nat.log 2 m + 1) (hell : ell = Nat.clog 2 H + 1)
    (he : 64 ≤ ell) (hd : D+4 ≤ ell) (hl : lam=2 ∨ lam=3) (C : ℕ) :
    H * gateBuild ell lam C D hl ≤ 2*C*m := by
  have hg : gateBuild ell lam C D hl ≤ (2*C)*(2^(H/4)*H) := by
    calc
      _ ≤ ∑ _i ∈ levels ell, 2*C*2^(H/4) := by
        unfold gateBuild generation
        refine sum_le_sum fun i hi => ?_
        exact (ShortCost.generatorWork_le hl C D (2^i)).trans
          (Nat.mul_le_mul_left _ (gatePower_le hell he hi hd))
      _ ≤ H * (2*C*2^(H/4)) := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (levels_size_le hell he)
      _ = _ := by ring
  calc
    _ ≤ H*(2*C*(2^(H/4)*H)) := Nat.mul_le_mul_left _ hg
    _ = 2*C*(H*(2^(H/4)*H^1)) := by rw [pow_one,mul_left_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (preparation_le hH hell he (by omega))

end BSV2.Boundary
