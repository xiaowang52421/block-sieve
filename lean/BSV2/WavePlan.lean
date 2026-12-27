import BSV2.WaveProgram

/-! Every layer uses its real support. Both zeros and occupied columns are
charged for tape initialization, replay and extraction. -/
namespace BSV2.Cost
open Finset Wave Packed Supply Tensor
variable {b n p d L S t k c K : ℕ} {D : Design p d n L S} {α : ℝ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E] {P : Layout S}

theorem period_cap (D : Design p d n L S) (hs : Resolution n S) : D.layout.N < 2^H n := by
  have hp : 0 < padding n := by unfold padding; positivity
  exact (((Nat.le_mul_of_pos_left _ (Nat.mul_pos hp D.layout.rankPos)).trans D.padOK).trans
    hs.2.1).trans_lt (Boundary.power_height rfl)

theorem long_height (hn : 2^(3*ell n^8) ≤ D.layout.N) : H n ≤ D.layout.N :=
  (height_lt n).le.trans ((Nat.pow_le_pow_right (by decide : 0<2)
    (show ell n ≤ 3*ell n^8 by have := ell_linear n (show 1 ≤ 8 by decide);omega)).trans hn)

theorem log_cap (D : Design p d n L S) (hs : Resolution n S) (j : ℕ) :
    deficit D.layout.N j ≤ H n := by
  have hz := Nat.log_lt_of_lt_pow D.layout.periodPos.ne' (period_cap D hs)
  unfold deficit
  omega

noncomputable def goal (D : Design p d n L S) (k : ℕ) (α : ℝ) (j : ℕ) :=
  (load n k:ℝ)*D.layout.e*D.layout.r*D.layout.N*profile (H n) α (deficit D.layout.N j)

def footprint (P : Layout S) (b n : ℕ) := Fintype.card (WordIx P (Boundary.lanes b (H n)))

theorem footprint_eq (P : Layout S) (b n : ℕ) :
    footprint P b n = tasks b n P.r * (P.N*P.e) := by simp [footprint,WordIx,tasks]

def stripeCost (Q : Tapes b n P) (j : Level n) := traffic (Q j)

structure Plan (D : Design p d n L S) (A : Tags n S) where
  circuit : Tapes (p^(d+1)) n D.layout
  grid : Level n → GridPlan D
  certified : Correct D.data A circuit

namespace Plan
variable {A : Tags n S} (Q : Plan D A)

def pass (j : Level n) :=
  footprint D.layout (p^(d+1)) n + (Q.circuit j).size

noncomputable def setup (t c : ℕ) (α : ℝ) (j : Level n) :=
  (Q.grid j).preparation (deficit D.layout.N j.val) t c α

structure Bounds (t c k : ℕ) (α : ℝ) : Prop where
  work : ∀ j, (Q.pass j:ℝ)*H n ≤ 2*goal D k α j.val
  generate : ∀ j, Q.setup t c α j ≤ D.layout.N * perAddress D ^ setupPower t c

theorem front_le (j : Level n) : stripeCost Q.circuit j ≤ 10*Q.pass j := by
  unfold stripeCost traffic pass footprint
  omega

theorem rear_le (j : Level n) : stripeCost (back Q.circuit) j ≤ 20*Q.pass j := by
  unfold stripeCost traffic pass footprint back
  rw [Net.transpose_size]
  omega

end Plan

theorem make_plan (D : Design p d n L S) (hb : Ready n (p^(d+1)) t K)
    (hp : p.Prime) (hp' : p ≤ H n) (hl : Smooth n L) (hs : Resolution n S)
    (hn : 2^(3*ell n^8) ≤ D.layout.N) (hE : Sync.Local (AdjoinRoot D.poly))
    (hsh : Kernels (Scalar p d) (ell n) t α) (hα : (1:ℝ)/2 ≤ α) (hα' : α ≤ 1)
    (hk : sparseExponent t ≤ k) (c : ℕ) (A : Tags n S) :
    ∃ Q : Plan D A, Q.Bounds t c k α := by
  have he (j : Level n) := long_table D hb hp hp' hl hs hn hE hsh hα hα' (log_cap D hs j.val)
    (A.entries D.layout j.val) (A.thin D.layout j.val) hk c
  choose G w hw hbound hg hlo using he
  unfold Feasible at hw
  choose Q hQ hq using hw
  let M : Plan D A := ⟨Q,G,hQ⟩
  refine ⟨M,?_,hg⟩
  intro j
  have hu : M.pass j ≤ 2*w j := by
    rw [Plan.pass,footprint_eq]
    exact (Nat.add_le_add (hlo j) (hq j)).trans_eq (two_mul _).symm
  have h : (M.pass j:ℝ) ≤ 2*w j := by exact_mod_cast hu
  apply (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (H n))).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound j) (by norm_num)

end BSV2.Cost
