import BSV2.AscendingCompile
import BSV2.PaperAssemble

/-! An all-size source before rearranging the I/O. The cost of the small-size branch is finite and the main branch retains its own letter-for-letter denominator selection. -/
namespace BSV2.RAM.Ascending
open Machine Machine.UnitStep FiniteWords
open Cost Asymptotics Filter
variable {b K n R c t k : ℕ} {P : List Instr} {q : Cmd} {T a : ℕ → ℕ}

open Appendix.Gen

theorem body [NeZero b] {e : Expr} (hb : 2 ≤ b)
    (ha : Denominator a e) (h : ∀ i : Part b, Main.Staged a i) :
    ∃ (N c k : ℕ) (p : Cmd) (T : ℕ → ℕ),
      TablesWithin b c T (guarded N b (Recovery.assemble e b p)) ∧ Budgeted a k T := by
  obtain ⟨d,k,t,p,ht,hp⟩ := Main.implements h
  obtain ⟨N,hN⟩ := (Recovery.assemble_ok hb ha hp).complete
  refine ⟨N,_,max 9 k,p,_,correctWithin_iff_tablesWithin.mp hN,?_⟩
  apply ((Recovery.overhead_ok ha).add ht).mono
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [guardTime,ite_eq_right (not_lt.mpr hn)]
  unfold Recovery.overhead Recovery.total
  omega

theorem overhead (u v : ℕ) (ht : Budgeted a k T) :
    Budgeted a k (fun n => u*(n.sqrt+1) + (T n+v*(n.sqrt+1))) := by
  have h (z : ℕ) : Budgeted a 0 (fun n => z*(n.sqrt+1)) :=
    Budgeted.linear a z (Eventually.of_forall fun _ => Nat.mul_le_mul_left _ (by omega))
  simpa only [max_eq_left (Nat.zero_le k),max_eq_right (Nat.zero_le k)] using
    (h u).add (ht.add (h v))

end BSV2.RAM.Ascending
