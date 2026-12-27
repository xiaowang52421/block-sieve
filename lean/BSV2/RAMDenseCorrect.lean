import BSV2.RAMDenseBalance
import BSV2.RAMCRTReduction

/-! Run the entire algorithm, including correction, CRT and all small inputs,
with a fixed integer balance denominator. No program is given as an assumption. -/
namespace BSV2.RAM.Main.Job.Dense
open Wave Boundary Cost Planes Appendix.Gen.Emit Filter Finset SparseCount
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d b n S G U N k B : ℕ} {α : ℝ}
noncomputable section

open Asymptotics

theorem stage {F : Provider (p^(d+1))} [Fact p.Prime] {m : ℕ}
    (v : F.Valid) (hm : 0<m) (h : ∀ᶠ n in atTop, F.alpha n ≤ 1 ∧
      F.alpha n ≤ 2*(1/(m:ℝ))) : Stages p d b (fun _ => m) :=
  (program b v (a:=fun _ => m) (Eventually.of_forall fun _ => hm) h).stages

theorem component {m : ℕ} (i : Part b) {F : Provider i.modulus}
    (v : F.Valid) (hm : 0<m) (h : ∀ᶠ n in atTop, F.alpha n ≤ 1 ∧
      F.alpha n ≤ 2*(1/(m:ℝ))) : Staged (fun _ => m) i := by
  let : Fact i.val.Prime := ⟨i.prime⟩
  exact stage (p:=i.val) (d:=i.exponent) (b:=b) v hm h

theorem fixed_order {m : ℕ} {t : ℕ → ℕ} (h : Budgeted (fun _ => m) k t) :
    (fun n => (t n:ℝ)) =O[atTop] (fun n => Cost.target (1/(m:ℝ)) n * (ell n:ℝ)^k) := by
  obtain ⟨C,hC⟩ := h
  apply IsBigO.of_bound (C:ℝ)
  filter_upwards [hC] with n hn
  unfold rateScale at hn
  unfold Cost.target
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact hn.trans_eq (by ring)

def Achieved (b : ℕ) (ε : ℝ) :=
  ∃ (c k : ℕ) (T : ℕ → ℕ) (q : Cmd), CorrectWithin b c T q ∧
    (fun n => (T n:ℝ)) =O[atTop] (fun n => Cost.target ε n*(ell n:ℝ)^k)

theorem fixed [NeZero b] {m : ℕ} (hb : 2≤b) (hm : 0<m)
    (h : ∀ i : Part b, Staged (fun _ => m) i) : Achieved b (1/(m:ℝ)) := by
  obtain ⟨d,j,T,c,ht,hc⟩ := implements h
  obtain ⟨r,U,q,H,hU⟩ := Recovery.program_of_main hb (fixed_den hm) hc ht
  exact ⟨r,_,U,q,H,fixed_order hU⟩

end

end BSV2.RAM.Main.Job.Dense
