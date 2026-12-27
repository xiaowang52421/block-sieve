import BSV2.LunaEdgesInputSAssemble
import BSV2.LunaRateInputSBudget

/-! A fixed cutoff makes the supplied-resolution program correct at every legal size. -/
namespace BSV2.RAM.AtResolution
open Expr Filter Cost
variable {b d N n S : ℕ} {T : ℕ → ℕ → ℕ} {p : Cmd}

def guardTime (N : ℕ) (T : ℕ → ℕ → ℕ) (n S : ℕ) :=
  4 + if n < N then directTime n else T n S

theorem Steady.complete [NeZero b] (h : Steady b d T p) :
    ∃ N, Solves b (factor N b d) (guardTime N T) (guarded N b p) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨N,by unfold factor; omega,fun n S hr f g m s hi => ?_⟩
  obtain ⟨h₀,h₁,h₂⟩ := guard_room n N b d
  have E := lt_ok (slot_ok m 0 (s:=frame s [n,S]) (x:=n) rfl h₂.size) (lit_ok _ _ h₀) h₂.one
  by_cases hn : n < N
  · obtain ⟨w,W,_,hw⟩ := fallback_ok h₂ (push s S) (f:=f) (g:=g)
      (fun _ _ => rfl) (fun _ _ => rfl) hi
    rw [ite_eq_left hn] at E
    refine ⟨w,?_,hw⟩
    rw [guardTime,ite_eq_left hn]
    exact (Cmd.yes_ok E (by decide) W _).mono (by omega)
  · obtain ⟨w,W,hw⟩ := hN n (by omega) S hr f g m s hi
    rw [ite_eq_right hn] at E
    refine ⟨w,?_,hw⟩
    rw [guardTime,ite_eq_right hn]
    exact (Cmd.no_ok E _ (W.expand h₁)).mono (by omega)

end BSV2.RAM.AtResolution
