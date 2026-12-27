import BSV2.AppendixBankInvoke

/-!
A failed stage is signalled by the same selector that the top-level
fallback can test. In that case this subprogram performs no store and
does not inspect any length or output address. Both cases have explicit
bounds, including every finite exception.
-/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n N : ℕ} {A : Machines b}
  {s m w : Mem} {q : Part b}
attribute [local instance] part_ne
variable (D : Suite A) (C : Component A q)

theorem status (D : Suite A) (v : ℕ) :
    (D.registry.output v=0 ∧ v < D.registry.spent 3) ∨
      (3 ≤ D.registry.output v ∧ D.registry.spent (D.registry.output v) ≤ v) := by
  unfold Registry.output
  by_cases h : 3 < D.registry.miss v
  · rw [ite_eq_left h]
    exact Or.inr ⟨by omega,D.registry.spent_iff.mpr (by omega)⟩
  · rw [ite_eq_right h]
    exact Or.inl ⟨rfl,lt_of_not_ge (fun hv => h (D.registry.spent_iff.mp hv))⟩

theorem stage_status (D : Suite A) (n : ℕ) :
    (Cost.stage D.registry.spent n=0 ∧ ell n < D.registry.spent 3) ∨
      (3 ≤ Cost.stage D.registry.spent n ∧
        D.registry.spent (Cost.stage D.registry.spent n) ≤ ell n) := by
  rw [D.registry.stage_eq]
  exact status D _

theorem prepare_success (s m : Mem) (he : j=D.registry.output v)
    (hj : 3 ≤ j) (hv : D.registry.spent j ≤ v)
    (hr : room v ≤ B) (hl : D.largest ≤ B) (hb : Enough C B t v N) :
    ∃ w, Cmd.Runs m (params s t v N) B (time D C v (Nat.log 2 N)) w (prepare D C) ∧
      Keeps t (size v (Nat.log 2 N)) m w ∧ Installed A q j t v N w := by
  have rj := D.selector_ok (m:=m) (s:=params s t v N) (credit:=1) (v:=v) rfl hr hl
  rw [← he] at rj
  have rz := Expr.slot_ok (s:=push (params s t v N) j) m 0 (x:=j) rfl (Expr.result_le rj)
  obtain ⟨w,hc,hk,hp⟩ := invoke_ok D C m s hj hv hr hl hb
  exact ⟨w,(Cmd.save_ok rj (Cmd.yes_ok rz (by omega) hc .skip)).mono
    (le_trans (by omega) (invokeTime_bound D C v (Nat.log 2 N))),hk,hp⟩

theorem prepare_unavailable (s m : Mem) (t N : ℕ) (hv : v < D.registry.spent 3)
    (hr : room v ≤ B) (hl : D.largest ≤ B) :
    Cmd.Runs m (params s t v N) B (D.time v+4) m (prepare D C) := by
  have hz := (status D v).resolve_right (fun h =>
    hv.not_ge ((D.registry.spent_mono h.1).trans h.2))
  have rj := D.selector_ok (m:=m) (s:=params s t v N) (credit:=1) (v:=v) rfl hr hl
  rw [hz.1] at rj
  have rz := Expr.slot_ok (s:=push (params s t v N) 0) m 0 (x:=0) rfl (Nat.zero_le B)
  have hskip : Cmd.Runs m (push (params s t v N) 0) B 1 m .skip :=
    Trace.good_pay m (Nat.zero_le B) 1
  exact Cmd.save_ok rj (Cmd.no_ok rz _ hskip)

theorem prepare_ok (s m : Mem) (hv : D.registry.spent 3 ≤ ell n)
    (hr : room (ell n) ≤ B) (hl : D.largest ≤ B) (hb : Enough C B t (ell n) N) :
    ∃ w, Cmd.Runs m (params s t (ell n) N) B (time D C (ell n) (Nat.log 2 N)) w
        (prepare D C) ∧
      Keeps t (size (ell n) (Nat.log 2 N)) m w ∧
      Installed A q (Cost.stage D.registry.spent n) t (ell n) N w := by
  have h := (stage_status D n).resolve_left (fun e => e.2.not_ge hv)
  exact prepare_success D C s m (D.registry.stage_eq n) h.1 h.2 hr hl hb

end BSV2.Appendix.Gen.Emit.Bank
