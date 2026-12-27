import BSV2.PaperCompile

/-! The guard is the only use of the asymptotic cutoff. The same selector expression that proves the denominator bound occurs in the compiled command, before the table and correction phases. -/
namespace BSV2.Paper
open RAM RAM.Machine RAM.Machine.UnitStep
open Cost Asymptotics Filter Topology
variable {b K R n S k : ℕ} {P : List Instr} {α : ℝ}

open Appendix.Gen

theorem assemble [NeZero b] {a : ℕ → ℕ} {e : Expr} (hb : 2 ≤ b)
    (ha : Denominator a e) (h : ∀ i : Part b, Main.Staged a i) :
    ∃ (N c k : ℕ) (p : Cmd),
      let P := Machine.compile (guarded N b (Recovery.assemble e b p))
      let K := Machine.width b c P
      let R := Machine.slots P+1
      Solves b K R P ∧ (∀ n, (quotients n).card ≤ worstTime b K R P n) ∧
        Budgeted a k (worstTime b K R P) := by
  obtain ⟨d,k,t,p,ht,hp⟩ := Main.implements h
  obtain ⟨N,hN⟩ := (Recovery.assemble_ok hb ha hp).complete
  refine ⟨N,factor N b (50+d),max 9 k,p,compiled_rate hb hN ?_⟩
  apply ((Recovery.overhead_ok ha).add ht).mono
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [guardTime,ite_eq_right (not_lt.mpr hn)]
  unfold Recovery.overhead Recovery.total
  omega

end BSV2.Paper
