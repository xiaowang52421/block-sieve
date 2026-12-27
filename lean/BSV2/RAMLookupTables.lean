import BSV2.RAMArrays
import BSV2.Grid

/-! Integer table generation for the logarithmic grid. The two passes
use only the earlier cells of the respective output array. -/
namespace BSV2.RAM.Lookup
open Expr Grid
variable {s m : Mem} {i j B d N t n : ℕ}

def tabulate (i j : ℕ) (e : Expr) : Cmd :=
  .save (op .add (reg j) (lit 1)) (stream (i+1) 0 e)

theorem tabulate_ok {e : Expr} (ha : d+(N+1) ≤ B) (hd : s i = d) (hn : s j = N)
    (f : ℕ → ℕ)
    (step : ∀ r ≤ N, ∀ v, ArrayAt v d r f →
      Runs v (push (push s (N+1)) r) B t (f r) e) :
    ∃ w, Cmd.Runs m s B (7+(N+1)*(t+7)) w (tabulate i j e) ∧
      Keeps d (N+1) m w ∧ ArrayAt w d (N+1) f := by
  have a := slot_ok m j hn (show N ≤ B by omega)
  have h := add_ok a (lit_ok _ _ (show 1 ≤ B by omega)) (by omega)
  obtain ⟨w,hw,hp⟩ := stream_data (s:=push s (N+1)) (i:=i+1) (j:=0)
    (m:=m) ha hd rfl f (fun _ hr v _ hv => step _ (Nat.le_of_lt_succ hr) v hv)
  exact ⟨w,(Cmd.save_ok h hw).mono (by omega),hp⟩

def logCell (i : ℕ) :=
  branch (op .lt (reg 0) (lit 2)) (lit 0)
    (op .add (indexE (i+2) (op .div (reg 0) (lit 2))) (lit 1))

def logarithms (i j : ℕ) := tabulate i j (logCell i)

theorem log_le (n : ℕ) : Nat.log 2 n ≤ n :=
  (Nat.log_le_clog _ _).trans (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)

theorem logs_ok (m : Mem) (ha : d+(n+1) ≤ B) (hb : 2 ≤ B) (hd : s i = d) (hn : s j = n) :
    ∃ w, Cmd.Runs m s B (7+(n+1)*19) w (logarithms i j) ∧
      Keeps d (n+1) m w ∧ ArrayAt w d (n+1) (Nat.log 2) := by
  refine tabulate_ok (t:=12) ha hd hn _ ?_
  intro r hr v hv
  let u := push (push s (n+1)) r
  have a := slot_ok v 0 (s:=u) (x:=r) rfl (show r ≤ B by omega)
  have b := lit_ok v u hb
  have test := lt_ok a b (by omega)
  rcases lt_or_ge r 2 with h|h
  · rw [Nat.log_of_lt h]
    exact (yes_ok test (by simp [h]) (lit_ok _ _ (Nat.zero_le _))
      (op .add (indexE (i+2) (op .div (reg 0) (lit 2))) (lit 1))).mono (by decide)
  · rw [ite_eq_right h.not_gt] at test
    have hx := log_le (r/2)
    have l := index_ok (s:=u) (i:=i+2) (B:=B) (by omega : d+r ≤ B) hd hv
      (div_ok a b (by decide)) (by omega) (by omega)
    rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) h]
    exact no_ok test (lit 0) (add_ok l (lit_ok _ _ (show 1 ≤ B by omega)) (by omega))

def cumul (N r : ℕ) := cumulative N (N+r)

theorem cumul_succ (N r : ℕ) : cumul N (r+1) = cumul N r + N^2/(N+r) := by
  rw [cumul,cumul,← Nat.add_assoc,Grid.step (by omega : N ≤ N+r)]

theorem cumul_le (N r : ℕ) : cumul N r ≤ N^2*r := by
  induction r with
  | zero => simp [cumul,cumulative]
  | succ r ih =>
    rw [cumul_succ,Nat.mul_succ]
    exact Nat.add_le_add ih (Nat.div_le_self ..)

def cumCell (i j : ℕ) :=
  let p := op .sub (reg 0) (lit 1)
  let N := reg (j+2)
  branch (reg 0)
    (op .add (indexE (i+2) p) (op .div (op .mul N N) (op .add N p))) (lit 0)

def sums (i j : ℕ) := tabulate i j (cumCell i j)

theorem sums_ok (m : Mem) (ha : d+(N+1) ≤ B) (hn : 0 < N) (hb : N^3+2*N ≤ B)
    (hd : s i = d) (he : s j = N) :
    ∃ w, Cmd.Runs m s B (7+(N+1)*27) w (sums i j) ∧
      Keeps d (N+1) m w ∧ ArrayAt w d (N+1) (cumul N) := by
  refine tabulate_ok (t:=20) ha hd he _ ?_
  intro r hr v hv
  let u := push (push s (N+1)) r
  have a := slot_ok v 0 (s:=u) (x:=r) rfl (show r ≤ B by omega)
  have b := slot_ok v (j+2) (s:=u) he (show N ≤ B by omega)
  rcases r with _|r
  · rw [show cumul N 0 = 0 by simp [cumul,cumulative]]
    unfold cumCell
    refine Trace.Good.mono (t:=3) ?_ (by decide)
    exact no_ok a _ (lit_ok _ _ (Nat.zero_le _))
  · have C : ∀ r ≤ N, cumul N r ≤ B := by
      intro z hz
      exact (cumul_le _ _).trans ((Nat.mul_le_mul_left _ hz).trans
        (by rw [← pow_succ]; exact (Nat.le_add_right _ _).trans hb))
    have p := sub_ok a (lit_ok _ _ (show 1 ≤ B by omega))
    rw [Nat.succ_sub_one] at p
    have l := index_ok (s:=u) (i:=i+2) (B:=B) (by omega : d+(r+1) ≤ B) hd hv p
      (Nat.lt_succ_self _) (C _ (by omega))
    have hs := Nat.pow_le_pow_right hn (by decide : 2 ≤ 3)
    have sq' := mul_ok b b (by rw [← sq]; omega)
    have hsum := add_ok b p (by omega)
    have num := div_ok sq' hsum (by omega)
    rw [← sq] at num
    have c := C _ hr
    rw [cumul_succ] at c ⊢
    exact yes_ok a (Nat.succ_ne_zero _) (add_ok l num c) (lit 0)

end BSV2.RAM.Lookup
