import BSV2.DirectoryPut
import BSV2.LunaEdgesDirectoryStore
import BSV2.LunaMovesDirectoryTranslate

/-! Compile a virtual-memory command to a physical command using the
    initially-zero sparse directory. -/
namespace BSV2.RAM.Directory
open Trace

def compile (d : ℕ) (q : Cmd) : Cmd :=
  compileWith translate (fun d a b => put d (translate d a) (translate d b)) d q

theorem compile_ok {B w t T P d n k : ℕ} {z v v' s r m : Mem} {q : Cmd}
    (R : Room B w t T P) (H : Env d w t s r) (S : State B w t n z v m)
    (hn : n+k ≤ T) (hq : Cmd.Runs v s B k v' q) :
    ∃ n' m', n' ≤ n+k ∧ Cmd.Runs m r P (k*fee w) m' (compile d q) ∧
      State B w t n' z v' m' := by
  have hq' : Good B (Cmd.eval v s q).ticks (Cmd.eval v s q).out (Cmd.eval v s q) :=
    ⟨rfl,le_rfl,hq.2.2⟩
  have ht : ∀ {d n k x : ℕ} {z v s r m : Mem} {a : Expr},
      Env d w t s r → State B w t n z v m → n ≤ T →
      Expr.Runs v s B k x a → Expr.Runs m r P (k*fee w) x (translate d a) :=
    fun H S hn ha => translate_ok R H S hn ha
  have hp : ∀ {d n i j x y : ℕ} {m r : Mem} {a b : Expr},
      Header d w t r → Layout B w t n m → n < T →
      Expr.Runs m r P i x a → Expr.Runs m r P j y b → x ≤ B → y ≤ B →
      ∃ m', Cmd.Runs m r P (i+j+fee w) m' (put d a b) ∧ Appended w t n x y m m' :=
    fun H L hn ha hb hx hy => put_ok R H L hn ha hb hx hy
  obtain ⟨n',m',hn',hm,hs⟩ :=
    compileWith_sim R translate (fun d a b => put d (translate d a) (translate d b))
      ht (fun H S hn hq => store_sim R translate put ht hp H S hn hq) q H S
      (show n + (Cmd.eval v s q).ticks ≤ T from
        (Nat.add_le_add_left hq.2.1 n).trans hn) hq'
  refine ⟨n',m',?_,?_,?_⟩
  · exact hn'.trans (Nat.add_le_add_left hq.2.1 n)
  · exact hm.mono (Nat.mul_le_mul_right _ hq.2.1)
  · rw [← hq.1]
    exact hs

end BSV2.RAM.Directory
