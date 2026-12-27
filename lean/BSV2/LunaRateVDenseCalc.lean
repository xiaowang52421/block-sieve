import BSV2.LunaRateVDenseHeadersRun
import BSV2.GenLog

/-! Compute the largest admissible width using a capped power, so the
volume is allowed to be a wide value. -/
namespace BSV2.Appendix.Gen.Emit.Bank

open BSV2.RAM.Gen (Scope Calc)
open BSV2.Appendix.Gen.Emit (Short Wide)
noncomputable section

theorem denseK_eq_log_min (g V : ℕ) : denseK g V = Nat.log 2 (min (2^g) V) := by
  by_cases h : V ≤ 2^g
  · have hh : Nat.log 2 V ≤ g := by
      have ht := Nat.log_mono_right (b:=2) h
      rwa [Nat.log_pow (by decide : 1 < 2)] at ht
    rw [denseK, min_eq_right hh, min_eq_right h]
  · have hv : 2^g ≤ V := by omega
    have hh : g ≤ Nat.log 2 V := Nat.le_log_of_pow_le (by decide : 1 < 2) hv
    rw [denseK, min_eq_left hh, min_eq_left hv, Nat.log_pow (by decide : 1 < 2)]

variable {X : Type} {Γ : Scope X} {g V : X → ℕ}

theorem denseK_short (hg : Short Γ.toFrame g) :
    Short Γ.toFrame (fun x => denseK (g x) (V x)) :=
  hg.mono fun _ => min_le_left ..

theorem denseK_calc (cg : BSV2.RAM.Gen.Calc Γ g) (sg : Short Γ.toFrame g) (cv : BSV2.RAM.Gen.Calc Γ V)
    (hv : ∀ x, 0 < V x) : BSV2.RAM.Gen.Calc Γ (fun x => denseK (g x) (V x)) := by
  have cp : BSV2.RAM.Gen.Calc Γ (fun x => min (2^g x) (V x)) :=
    (BSV2.RAM.Gen.Calc.const 2).cap (fun _ => by decide) cg sg cv
  have hp (x : X) : 0 < min (2^g x) (V x) := lt_min (by positivity) (hv x)
  have cc : BSV2.RAM.Gen.Calc Γ (fun x => Nat.clog 2 (min (2^g x) (V x)+1)) :=
    (BSV2.RAM.Gen.Calc.const 2).clogBound (fun _ => by decide) (cp.add (.const 1))
      (cg.add (.const 1)) (sg.add (.const 1)) (fun x => by
        apply Nat.clog_le_of_le_pow
        rw [pow_succ]
        have := min_le_left (2^g x) (V x)
        have ht : 0 < 2^g x := by positivity
        omega)
  apply (cc.sub (.const 1)).congr
  intro x
  rw [BSV2.RAM.log_eq_clog (hp x), Nat.add_sub_cancel, ← denseK_eq_log_min]

end
end BSV2.Appendix.Gen.Emit.Bank


