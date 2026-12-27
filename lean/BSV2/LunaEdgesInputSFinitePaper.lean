import BSV2.LunaEdgesInputSFiniteOn
import BSV2.LunaEdgesInputSGuard
import BSV2.LunaRateInputSRange

/-! The paper interval includes small sizes outside the internal resolution contract. -/
namespace BSV2.RAM.AtResolution
open Expr Filter Cost
variable {b c N : ℕ} {T : ℕ → ℕ → ℕ} {q : Cmd}

abbrev PaperSolves := SolvesOn PaperRange
abbrev FinitePaperSolves := FiniteOn PaperRange

def PaperSteady (b c : ℕ) (T : ℕ → ℕ → ℕ) (q : Cmd) :=
  ∀ᶠ n : ℕ in atTop, ∀ S : ℕ, PaperRange n S →
    ∀ (f g : ℕ → ZMod b) (m s : Mem), Inputs n (pref f) (pref g) m →
    ∃ w, Cmd.Runs m (frame s [n,S]) (2^wordBits n c-1) (T n S) w q ∧
      Holds n 2 (pref (dirMul f g)) w

theorem Solves.paperSteady (h : Solves b c T q) : PaperSteady b c T q := by
  filter_upwards [paperRange_resolution] with n hn
  intro S hs
  exact h.2 n S (hn S hs)

theorem PaperSteady.complete [NeZero b] (h : PaperSteady b c T q) :
    ∃ N, PaperSolves b (factor N b c) (guardTime N T) (guarded N b q) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨N,by unfold factor; omega,fun n S hs f g m s hi => ?_⟩
  obtain ⟨h₀,_,h₂⟩ := guard_room n N b c
  have E := lt_ok (slot_ok m 0 (s:=frame s [n,S]) (x:=n) rfl h₂.size) (lit_ok _ _ h₀) h₂.one
  by_cases hn : n < N
  · obtain ⟨w,W,_,hw⟩ := fallback_ok h₂ (push s S) (f:=f) (g:=g)
      (fun _ _ => rfl) (fun _ _ => rfl) hi
    rw [ite_eq_left hn] at E
    refine ⟨w,?_,hw⟩
    rw [guardTime,ite_eq_left hn]
    exact (Cmd.yes_ok E (by decide) W _).mono (by omega)
  · obtain ⟨w,W,hw⟩ := hN n (by omega) S hs f g m s hi
    rw [ite_eq_right hn] at E
    have hB : 2^wordBits n c-1 ≤ 2^wordBits n (factor N b c)-1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2)
        (wordBits_mono n (by unfold factor; omega))) _
    have W' : Cmd.Runs m (frame s [n,S]) (2^wordBits n (factor N b c)-1) (T n S) w q :=
      ⟨W.1,W.2.1,W.2.2.1.trans hB,W.2.2.2⟩
    refine ⟨w,?_,hw⟩
    rw [guardTime,ite_eq_right hn]
    exact (Cmd.no_ok E _ W').mono (by omega)

theorem Solves.paper [NeZero b] (h : Solves b c T q) :
    ∃ N, PaperSolves b (factor N b c) (guardTime N T) (guarded N b q) :=
  h.paperSteady.complete

theorem paperSolves_finite [NeZero b] (h : PaperSolves b c T q) :
    FinitePaperSolves b (c+b+8) T q :=
  finiteOn_of_solvesOn h (fun _ _ hs => hs.2)

theorem Solves.paper_finite [NeZero b] (h : Solves b c T q) :
    ∃ N, FinitePaperSolves b (factor N b c+b+8) (guardTime N T) (guarded N b q) := by
  obtain ⟨N,hN⟩ := h.paper
  exact ⟨N,paperSolves_finite hN⟩

end BSV2.RAM.AtResolution
