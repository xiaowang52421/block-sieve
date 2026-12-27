import BSV2.LunaEdgesDirectoryLoop

/-! Compilation of commands over the sparse virtual memory. The expression
    translator and the record writer are supplied with their simulation laws. -/
namespace BSV2.RAM.Directory
open Trace

def compileWith (tr : ℕ → Expr → Expr) (wr : ℕ → Expr → Expr → Cmd) :
    ℕ → Cmd → Cmd
  | _, .skip => .skip
  | d, .store a b => wr d a b
  | d, .seq a b => .seq (compileWith tr wr d a) (compileWith tr wr d b)
  | d, .branch a b c => .branch (tr d a) (compileWith tr wr d b) (compileWith tr wr d c)
  | d, .save a b => .save (tr d a) (compileWith tr wr (d+1) b)
  | d, .repeatN a b => .repeatN (tr d a) (compileWith tr wr (d+1) b)

theorem cmd_branch_yes {m r : Mem} {P i j x : ℕ} {a : Expr} {b c : Cmd}
    {m' : Mem} (ha : Expr.Runs m r P i x a) (hx : x ≠ 0)
    (hb : Cmd.Runs m r P j m' b) :
    Cmd.Runs m r P (i+(1+j)) m' (.branch a b c) := by
  unfold Cmd.Runs
  rw [Cmd.eval]
  apply ha.bind
  apply (good_pay () (Nat.zero_le P) 1).bind
  simpa only [hx, ite_false] using hb

theorem cmd_branch_no {m r : Mem} {P i j : ℕ} {a : Expr} {b c : Cmd}
    {m' : Mem} (ha : Expr.Runs m r P i 0 a)
    (hc : Cmd.Runs m r P j m' c) :
    Cmd.Runs m r P (i+(1+j)) m' (.branch a b c) := by
  unfold Cmd.Runs
  rw [Cmd.eval]
  apply ha.bind
  apply (good_pay () (Nat.zero_le P) 1).bind
  exact hc

section
variable {B w t T P : ℕ} (R : Room B w t T P)
variable (tr : ℕ → Expr → Expr) (wr : ℕ → Expr → Expr → Cmd)
variable
  (ht : ∀ {d n k x : ℕ} {z v s r m : Mem} {a : Expr},
    Env d w t s r → State B w t n z v m → n ≤ T →
    Expr.Runs v s B k x a → Expr.Runs m r P (k*fee w) x (tr d a))
  (hw : ∀ {d n : ℕ} {z v s r m : Mem} {a b : Expr},
    Env d w t s r → State B w t n z v m →
    (hn : n + (Cmd.eval v s (.store a b)).ticks ≤ T) →
    Good B (Cmd.eval v s (.store a b)).ticks (Cmd.eval v s (.store a b)).out
      (Cmd.eval v s (.store a b)) →
    ∃ n' m', n' ≤ n + (Cmd.eval v s (.store a b)).ticks ∧
      Good P ((Cmd.eval v s (.store a b)).ticks * fee w) m'
        (Cmd.eval m r (wr d a b)) ∧ State B w t n' z (Cmd.eval v s (.store a b)).out m')

include R ht hw

/-- Canonical trace form. The source trace itself determines the charge, even
    when loop iterations execute different branches. -/
theorem compileWith_sim (q : Cmd) :
    ∀ {d n : ℕ} {z v s r m : Mem}, Env d w t s r → State B w t n z v m →
      n + (Cmd.eval v s q).ticks ≤ T →
      Good B (Cmd.eval v s q).ticks (Cmd.eval v s q).out (Cmd.eval v s q) →
      ∃ n' m', n' ≤ n + (Cmd.eval v s q).ticks ∧
        Good P ((Cmd.eval v s q).ticks * fee w) m' (Cmd.eval m r (compileWith tr wr d q)) ∧
        State B w t n' z (Cmd.eval v s q).out m' := by
  induction q with
  | skip =>
    intro d n z v s r m H S hn hq
    refine ⟨n,m,?_,?_,S⟩
    · exact Nat.le_add_right ..
    · exact (good_pay m (Nat.zero_le P) 1).mono (by
        change 1 ≤ 1 * fee w
        have := fee_pos w
        omega)
  | store a b =>
    intro d n z v s r m H S hn hq
    exact hw H S hn hq
  | seq a b ia ib =>
    intro d n z v s r m H S hn hq
    change Good B _ _ ((Cmd.eval v s a).bind fun v' => Cmd.eval v' s b) at hq
    change n + ((Cmd.eval v s a).ticks + (Cmd.eval (Cmd.eval v s a).out s b).ticks) ≤ T at hn
    have ha := TraceParts.left hq
    have hb := TraceParts.right hq
    obtain ⟨n₁,m₁,hn₁,hm₁,hs₁⟩ := ia H S (by omega) ha
    obtain ⟨n₂,m₂,hn₂,hm₂,hs₂⟩ := ib H hs₁ (by omega) hb
    refine ⟨n₂,m₂,?_,?_,hs₂⟩
    · change n₂ ≤ n + ((Cmd.eval v s a).ticks + (Cmd.eval (Cmd.eval v s a).out s b).ticks)
      omega
    · change Good P (((Cmd.eval v s a).ticks + (Cmd.eval (Cmd.eval v s a).out s b).ticks) * fee w)
        m₂ (Cmd.eval m r (.seq (compileWith tr wr d a) (compileWith tr wr d b)))
      rw [Cmd.eval, Nat.add_mul]
      exact hm₁.bind hm₂
  | branch a b c ib ic =>
    intro d n z v s r m H S hn hq
    change Good B _ _ ((Expr.eval v s a).bind fun x =>
      (pay () 1 0).bind fun _ => if x = 0 then Cmd.eval v s c else Cmd.eval v s b) at hq
    have ha := TraceParts.left hq
    have hrest := TraceParts.right hq
    have hb := TraceParts.right hrest
    have htime' : n + ((Expr.eval v s a).ticks +
      (1 + (if (Expr.eval v s a).out = 0 then Cmd.eval v s c else Cmd.eval v s b).ticks)) ≤ T := hn
    have ht' := ht H S (show n ≤ T by omega) ha
    by_cases hx : (Expr.eval v s a).out = 0
    · have hc : Good B (Cmd.eval v s c).ticks (Cmd.eval v s c).out (Cmd.eval v s c) := by
        simpa only [Cmd.eval, Trace.bind, Trace.pay, hx, ite_true, Nat.zero_add] using hb
      obtain ⟨n₁,m₁,hn₁,hm₁,hs₁⟩ := ic H S (by simp only [hx, ite_true] at htime'; omega) hc
      refine ⟨n₁,m₁,?_,?_,?_⟩
      · change n₁ ≤ n + ((Expr.eval v s a).ticks +
          (1 + (if (Expr.eval v s a).out = 0 then Cmd.eval v s c else Cmd.eval v s b).ticks))
        simp only [hx, ite_true]
        omega
      · change Good P _ m₁ (Cmd.eval m r (.branch (tr d a) (compileWith tr wr d b) (compileWith tr wr d c)))
        apply Good.mono (cmd_branch_no (by simpa only [hx] using ht') hm₁)
        change (Expr.eval v s a).ticks * fee w + (1 + (Cmd.eval v s c).ticks * fee w) ≤
          ((Expr.eval v s a).ticks +
            (1 + (if (Expr.eval v s a).out = 0 then Cmd.eval v s c else Cmd.eval v s b).ticks)) * fee w
        simp only [hx, ite_true, Nat.add_mul]
        have := fee_pos w
        omega
      · simpa only [Cmd.eval, Trace.bind, Trace.pay, hx, ite_true] using hs₁
    · have hb' : Good B (Cmd.eval v s b).ticks (Cmd.eval v s b).out (Cmd.eval v s b) := by
        simpa only [Cmd.eval, Trace.bind, Trace.pay, hx, ite_false, Nat.zero_add] using hb
      obtain ⟨n₁,m₁,hn₁,hm₁,hs₁⟩ := ib H S (by simp only [hx, ite_false] at htime'; omega) hb'
      refine ⟨n₁,m₁,?_,?_,?_⟩
      · change n₁ ≤ n + ((Expr.eval v s a).ticks +
          (1 + (if (Expr.eval v s a).out = 0 then Cmd.eval v s c else Cmd.eval v s b).ticks))
        simp only [hx, ite_false]
        omega
      · change Good P _ m₁ (Cmd.eval m r (.branch (tr d a) (compileWith tr wr d b) (compileWith tr wr d c)))
        apply Good.mono (cmd_branch_yes ht' hx hm₁)
        change (Expr.eval v s a).ticks * fee w + (1 + (Cmd.eval v s b).ticks * fee w) ≤
          ((Expr.eval v s a).ticks +
            (1 + (if (Expr.eval v s a).out = 0 then Cmd.eval v s c else Cmd.eval v s b).ticks)) * fee w
        simp only [hx, ite_false, Nat.add_mul]
        have := fee_pos w
        omega
      · simpa only [Cmd.eval, Trace.bind, Trace.pay, hx, ite_false] using hs₁
  | save a b ib =>
    intro d n z v s r m H S hn hq
    change Good B _ _ ((Expr.eval v s a).bind fun x =>
      (pay () 1 0).bind fun _ => Cmd.eval v (push s x) b) at hq
    have ha := TraceParts.left hq
    have hrest := TraceParts.right hq
    have hb := TraceParts.right hrest
    have htime : n + ((Expr.eval v s a).ticks +
      (1 + (Cmd.eval v (push s (Expr.eval v s a).out) b).ticks)) ≤ T := hn
    have ht' := ht H S (show n ≤ T by omega) ha
    obtain ⟨n₁,m₁,hn₁,hm₁,hs₁⟩ :=
      ib (H.push _) S (show n + (Cmd.eval v (push s (Expr.eval v s a).out) b).ticks ≤ T by omega) hb
    refine ⟨n₁,m₁,?_,?_,?_⟩
    · change n₁ ≤ n + ((Expr.eval v s a).ticks +
        (1 + (Cmd.eval v (push s (Expr.eval v s a).out) b).ticks))
      omega
    · change Good P _ m₁ (Cmd.eval m r (.save (tr d a) (compileWith tr wr (d+1) b)))
      apply Good.mono (Cmd.save_ok ht' hm₁)
      change (Expr.eval v s a).ticks * fee w +
        (1 + (Cmd.eval v (push s (Expr.eval v s a).out) b).ticks * fee w) ≤
        ((Expr.eval v s a).ticks +
          (1 + (Cmd.eval v (push s (Expr.eval v s a).out) b).ticks)) * fee w
      simp only [Nat.add_mul]
      have := fee_pos w
      omega
    · simpa only [Cmd.eval, Trace.bind, Trace.pay] using hs₁
  | repeatN a b ib =>
    intro d n z v s r m H S hn hq
    let f := fun i v' => Cmd.eval v' (push s i) b
    let g := fun i m' => Cmd.eval m' (push r i) (compileWith tr wr (d+1) b)
    change Good B _ _ ((Expr.eval v s a).bind fun k => loop f v k) at hq
    have ha := TraceParts.left hq
    have hb := TraceParts.right hq
    have htime : n + ((Expr.eval v s a).ticks +
      (loop f v (Expr.eval v s a).out).ticks) ≤ T := hn
    have ht' := ht H S (show n ≤ T by omega) ha
    have hs : ∀ i n' v' m', State B w t n' z v' m' →
        (hn' : n' + (f i v').ticks ≤ T) →
        Good B (f i v').ticks (f i v').out (f i v') →
        ∃ n'' m'', n'' ≤ n' + (f i v').ticks ∧
          Good P ((f i v').ticks * fee w) m'' (g i m') ∧
          State B w t n'' z (f i v').out m'' := by
      intro i n' v' m' hs' hn' hf
      exact ib (H.push i) hs' hn' hf
    have hl : (Expr.eval v s a).out ≤ P := (Expr.result_le ha).trans R.word
    obtain ⟨n₁,m₁,hn₁,hm₁,hs₁⟩ :=
      loop_sim f g hs _ hl (show n + (loop f v (Expr.eval v s a).out).ticks ≤ T by omega) S hb
    refine ⟨n₁,m₁,?_,?_,?_⟩
    · change n₁ ≤ n + ((Expr.eval v s a).ticks + (loop f v (Expr.eval v s a).out).ticks)
      omega
    · change Good P (((Expr.eval v s a).ticks + (loop f v (Expr.eval v s a).out).ticks) * fee w)
        m₁ ((Expr.eval m r (tr d a)).bind fun k => loop g m k)
      rw [Nat.add_mul]
      exact ht'.bind hm₁
    · simpa only [Cmd.eval, Trace.bind] using hs₁

end
end BSV2.RAM.Directory


