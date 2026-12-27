import BSV2.RecoverEmit

/-! Extend a single eventually correct instruction tree to all input
sizes. The cut-off is fixed once for the entire program. Its bit length
is included in the constant multiplying the word size. -/
namespace BSV2.RAM
open Expr Filter
variable {b d N n : ℕ} {t : ℕ → ℕ} {p : Cmd}

def Steady (b d : ℕ) (t : ℕ → ℕ) (p : Cmd) :=
  ∀ᶠ n in atTop, ∀ (f g : ℕ → ZMod b) (m s : Mem), Inputs n (pref f) (pref g) m →
    ∃ w, Cmd.Runs m (push s n) ((n+2)^d) (t n) w p ∧ Holds n 2 (pref (dirMul f g)) w

def guarded (N b : ℕ) (p : Cmd) := Cmd.branch (op .lt (reg 0) (lit N)) (fallback b) p
def guardTime (N : ℕ) (t : ℕ → ℕ) (n : ℕ) := 4 + if n<N then directTime n else t n
def factor (N b d : ℕ) := max (Nat.log 2 N+1) (max (wordFactor b) d)

theorem guard_room (n N b d : ℕ) :
    let B := 2^wordBits n (factor N b d)-1
    N ≤ B ∧ (n+2)^d ≤ B ∧ FitsTables b n B := by
  let c := factor N b d
  let B := 2^wordBits n c-1
  have h₀ : Nat.log 2 N+1 ≤ c := le_max_left ..
  have h₁ : wordFactor b ≤ c := le_trans (le_max_left ..) (le_max_right ..)
  have h₂ : d ≤ c := le_trans (le_max_right ..) (le_max_right ..)
  have ha : (n+2)^c ≤ B := Nat.le_sub_one_of_lt (word_fits n (by omega : 0<c))
  have hp := Nat.pow_le_pow_left (by omega : 2 ≤ n+2) c
  have hn : N < 2^c := (Nat.lt_pow_succ_log_self (by decide : 1<2) N).trans_le
    (Nat.pow_le_pow_right (by decide) h₀)
  have hw : 2^wordBits n (wordFactor b)-1 ≤ B := Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h₁)) _
  have h := tables_fit n b
  exact ⟨hn.le.trans (hp.trans ha),(Nat.pow_le_pow_right (by omega) h₂).trans ha,
    h.modulus.trans hw,h.words.trans hw⟩

theorem Steady.complete [NeZero b] (h : Steady b d t p) :
    ∃ N, CorrectWithin b (factor N b d) (guardTime N t) (guarded N b p) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨N,by unfold factor; omega,fun n f g m s hi => ?_⟩
  obtain ⟨h₀,h₁,h₂⟩ := guard_room n N b d
  have E := lt_ok (slot_ok m 0 (s:=push s n) (x:=n) rfl h₂.size) (lit_ok _ _ h₀) h₂.one
  by_cases hn : n<N
  · obtain ⟨w,W,_,hw⟩ := fallback_ok h₂ s (f:=f) (g:=g) (fun _ _ => rfl) (fun _ _ => rfl) hi
    rw [ite_eq_left hn] at E
    refine ⟨w,?_,hw⟩
    rw [guardTime,ite_eq_left hn]
    exact (Cmd.yes_ok E (by decide) W _).mono (by omega)
  · obtain ⟨w,W,hw⟩ := hN n (by omega) f g m s hi
    rw [ite_eq_right hn] at E
    refine ⟨w,?_,hw⟩
    rw [guardTime,ite_eq_right hn]
    exact (Cmd.no_ok E _ (W.expand h₁)).mono (by omega)

end BSV2.RAM
