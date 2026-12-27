import BSV2.LunaReachAscendingCode

/-! A bounded copy loop over disjoint source and destination regions. -/
namespace BSV2.RAM.Ascending

def sweep (m : Mem) (src dst : ℕ → ℕ) : ℕ → Mem
  | 0 => m
  | k+1 => write (sweep m src dst k) (dst k) (m (src k))

theorem sweep_keep (m : Mem) (src dst : ℕ → ℕ) {k a : ℕ}
    (h : ∀ i < k, a ≠ dst i) : sweep m src dst k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (if a = dst k then m (src k) else sweep m src dst k a) = m a
    rw [ite_eq_right (h k (by omega))]
    exact ih (fun i hi => h i (by omega))

theorem sweep_at (m : Mem) (src dst : ℕ → ℕ) {k i : ℕ} (hi : i < k)
    (hinj : ∀ a < k, ∀ b < k, dst a = dst b → a = b) :
    sweep m src dst k (dst i) = m (src i) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases he : i = k
    · subst i
      simp only [sweep,write,ite_true]
    · have hi' : i < k := by omega
      change (if dst i = dst k then m (src k) else sweep m src dst k (dst i)) = m (src i)
      rw [ite_eq_right (fun h => he (hinj i hi k (by omega) h))]
      exact ih hi' (fun a ha b hb => hinj a (by omega) b (by omega))

def copyLoop (src dst : Expr) : Cmd := .repeatN (.reg 0) (.store dst (.load src))

theorem copyLoop_ok (m s : Mem) {B z : ℕ} {src dst : ℕ → ℕ} {a d : Expr}
    (hs : s 0 = z) (hz : z ≤ B)
    (ha : ∀ (m' : Mem) i, i < z → Expr.Runs m' (push s i) B 100 (src i) a)
    (hd : ∀ (m' : Mem) i, i < z → Expr.Runs m' (push s i) B 100 (dst i) d)
    (hv : ∀ i < z, m (src i) ≤ B)
    (hsep : ∀ i < z, ∀ j < z, dst i ≠ src j) :
    Cmd.Runs m s B (3+z*205) (sweep m src dst z) (copyLoop a d) := by
  have hr : Expr.Runs m s B 1 z (.reg 0) := by
    simpa only [hs] using (Expr.reg_ok m 0 (show s 0 ≤ B by rw [hs]; exact hz))
  have hh : Cmd.Runs m s B (1+(2+z*(202+3))) (sweep m src dst z) (copyLoop a d) := by
    unfold copyLoop
    apply Cmd.repeat_ok hr (sweep m src dst) rfl
    intro i hi
    have he : sweep m src dst i (src i) = m (src i) :=
      sweep_keep m src dst (fun j hj => (hsep j (by omega) i hi).symm)
    have hv' : sweep m src dst i (src i) ≤ B := he.le.trans (hv i hi)
    have hc := Cmd.store_ok (hd (sweep m src dst i) i hi)
      (Expr.load_ok (ha (sweep m src dst i) i hi) hv')
    change Cmd.Runs (sweep m src dst i) (push s i) B _
      (write (sweep m src dst i) (dst i) (m (src i))) _
    rw [he] at hc
    exact hc
  exact hh.mono (by omega)

end BSV2.RAM.Ascending
