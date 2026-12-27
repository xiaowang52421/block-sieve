import BSV2.LunaEdgesDirectoryCompile
import BSV2.LunaSpaceDirectoryState

/-! A virtual store appends exactly one record. Its two expressions are
    translated before the append, using the original state. -/
namespace BSV2.RAM.Directory
open Trace

theorem store_sim
    {B w t T P d n : ℕ} {z v s r m : Mem} {a b : Expr}
    (R : Room B w t T P) (tr : ℕ → Expr → Expr) (put : ℕ → Expr → Expr → Cmd)
    (ht : ∀ {d n k x : ℕ} {z v s r m : Mem} {a : Expr},
      Env d w t s r → State B w t n z v m → n ≤ T →
      Expr.Runs v s B k x a → Expr.Runs m r P (k*fee w) x (tr d a))
    (hp : ∀ {d n i j x y : ℕ} {m r : Mem} {a b : Expr},
      Header d w t r → Layout B w t n m → n < T →
      Expr.Runs m r P i x a → Expr.Runs m r P j y b → x ≤ B → y ≤ B →
      ∃ m', Cmd.Runs m r P (i+j+fee w) m' (put d a b) ∧ Appended w t n x y m m')
    (H : Env d w t s r) (S : State B w t n z v m)
    (hn : n + (Cmd.eval v s (.store a b)).ticks ≤ T)
    (hq : Good B (Cmd.eval v s (.store a b)).ticks (Cmd.eval v s (.store a b)).out
      (Cmd.eval v s (.store a b))) :
    ∃ n' m', n' ≤ n + (Cmd.eval v s (.store a b)).ticks ∧
      Good P ((Cmd.eval v s (.store a b)).ticks * fee w) m'
        (Cmd.eval m r (put d (tr d a) (tr d b))) ∧
      State B w t n' z (Cmd.eval v s (.store a b)).out m' := by
  change Good B _ _ ((Expr.eval v s a).bind fun x =>
    (Expr.eval v s b).bind fun y => pay (write v x y) 1 0) at hq
  have ha := TraceParts.left hq
  have hr := TraceParts.right hq
  have hb := TraceParts.left hr
  have htime : n + ((Expr.eval v s a).ticks + ((Expr.eval v s b).ticks + 1)) ≤ T := hn
  have hx := Expr.result_le ha
  have hy := Expr.result_le hb
  have ha' := ht H S (show n ≤ T by omega) ha
  have hb' := ht H S (show n ≤ T by omega) hb
  obtain ⟨m',hm,hs⟩ := hp H.toHeader S.toLayout (show n < T by omega) ha' hb' hx hy
  have hs' := S.append hs R.bits hx hy
  refine ⟨n+1,m',?_,?_,?_⟩
  · change n+1 ≤ n + ((Expr.eval v s a).ticks + ((Expr.eval v s b).ticks + 1))
    omega
  · apply Good.mono hm
    change (Expr.eval v s a).ticks * fee w + (Expr.eval v s b).ticks * fee w + fee w ≤
      ((Expr.eval v s a).ticks + ((Expr.eval v s b).ticks + 1)) * fee w
    simp only [Nat.add_mul,one_mul]
    omega
  · simpa only [Cmd.eval, Trace.bind, Trace.pay] using hs'

end BSV2.RAM.Directory
