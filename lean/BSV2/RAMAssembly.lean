import BSV2.RAMComplete

/-! A precise remaining obligation on the main convolution. It must
execute on the registers and memory produced by the prefix. It may
reuse all scratch data except for the two columns needed for output. -/
namespace BSV2.RAM.Recovery
open Expr Cost Filter Asymptotics
variable {a t : ℕ → ℕ} {b d k : ℕ} {e : Expr} {p : Cmd}

def Implements (a : ℕ → ℕ) (b d : ℕ) (t : ℕ → ℕ) (p : Cmd) :=
  ∀ᶠ n in atTop, Smooth n (parameter n) → Resolution n (resolution a n) →
    ∀ B, (n+2)^(50+d) ≤ B → ∀ z : Space n b (resolution a n) B,
      ∀ (F G : ℕ → ZMod b) (m s : Mem), Inputs n F G m → Finished m z.labels F G →
      ∃ u, Cmd.Runs m (context s a n) B (t n) u p ∧ Columns u z.labels F G

def assemble (e : Expr) (b : ℕ) (p : Cmd) := enter e b (.seq p (output b))
def total (a t : ℕ → ℕ) (n : ℕ) := elapsed n (resolution a n)+(t n+outputTime n)

theorem assemble_ok [NeZero b] (hb : 2≤b) (ha : Denominator a e)
    (hp : Implements a b d t p) :
    Steady b (50+d) (total a t) (assemble e b p) := by
  filter_upwards [executes hb ha,hp] with n h hn
  intro f g m s hi
  let B := (n+2)^(50+d)
  have hw : (n+2)^50 ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨z,hz⟩ := h.2.2 B hw
  obtain ⟨v,_,hv,hf,V⟩ := hz _ _ m s hi (.seq p (output b))
  obtain ⟨u,U,hu⟩ := hn h.1 h.2.1 B le_rfl z _ _ v s hv hf
  obtain ⟨w,W,hw'⟩ := z.output_ok (Preparation.doneRegs s a n)
    (f:=f) (g:=g) (fun _ _ => rfl) (fun _ _ => rfl) hu
  exact ⟨w,V _ _ (Cmd.seq_ok U W),hw'⟩

def overhead (a : ℕ → ℕ) (n : ℕ) := elapsed n (resolution a n)+outputTime n+4

theorem overhead_ok (ha : Denominator a e) : Budgeted a 9 (overhead a) := by
  apply Budgeted.window (ha.mono fun _ h => h.1) (coefficient+120)
  filter_upwards [Preparation.executes ha] with n hn
  have hs := hn.2.1
  have hw := width_ge (n:=n) (S:=resolution a n) (by have := hs.1; omega) hs.2.1
  have hm : 1 ≤ n.sqrt := by have := hs.1; have := hs.2.1; omega
  have hc := Nat.le_mul_of_pos_right (width n (resolution a n)) (Nat.pow_pos (n:=9) (ell_pos n))
  unfold overhead
  linarith only [hc,hw,hm,time_small n,bound hs]

theorem program_of_main [NeZero b] (hb : 2≤b) (ha : Denominator a e)
    (hp : Implements a b d t p) (ht : Budgeted a k t) :
    ∃ (c : ℕ) (T : ℕ → ℕ) (q : Cmd), CorrectWithin b c T q ∧ Budgeted a (max 9 k) T := by
  obtain ⟨N,hN⟩ := (assemble_ok hb ha hp).complete
  refine ⟨_,_,_,hN,((overhead_ok ha).add ht).mono ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [guardTime,ite_eq_right (not_lt.mpr hn)]
  unfold overhead total
  omega

theorem quarter_of_main [NeZero b] (hb : 2≤b)
    (hp : Implements (fun _ => 4) b d t p) (ht : Budgeted (fun _ => 4) k t) :
    ∃ (c : ℕ) (T : ℕ → ℕ) (q : Cmd), CorrectWithin b c T q ∧
      (fun n => (T n:ℝ)) =O[atTop] (fun n => target (1/4) n * (ell n:ℝ)^(max 9 k)) := by
  obtain ⟨c,T,q,hq,hT⟩ := program_of_main hb quarter_den hp ht
  exact ⟨c,T,q,hq,hT.quarter⟩

theorem adaptive_of_main [NeZero b] (hb : 2≤b) {A : Appendix.Gen.Machines b}
    (D : Appendix.Gen.Suite A) (hp : Implements (den D.registry.spent) b d t p)
    (ht : Budgeted (den D.registry.spent) k t) :
    ∃ (c : ℕ) (T : ℕ → ℕ) (q : Cmd), CorrectWithin b c T q ∧
      ∀ ε : ℝ, 0 < ε → (fun n => (T n:ℝ)) =o[atTop] goalRate ε := by
  obtain ⟨c,T,q,hq,hT⟩ := program_of_main hb (adaptive_den D) hp ht
  exact ⟨c,T,q,hq,fun _ he => hT.subpower (den_to_top _) he⟩

end BSV2.RAM.Recovery
