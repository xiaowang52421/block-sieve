import BSV2.LunaReachDirectoryFetch
import BSV2.DirectoryKeep

/-! Copy a bounded interval of virtual addresses into physical output slots. -/
namespace BSV2.RAM.Directory
open Expr
variable {B w t T P d n dst len : ℕ} {s m z v : Mem}

private def copied (dst : ℕ) (m v : Mem) (i : ℕ) : Mem :=
  fun a => if dst ≤ a ∧ a < dst+i then v (a-dst) else m a

private theorem copied_zero (dst : ℕ) (m v : Mem) : copied dst m v 0 = m := by
  funext a
  simp only [copied,Nat.add_zero,show ¬ (dst ≤ a ∧ a < dst) by omega,↓reduceIte]

private theorem copied_step (dst : ℕ) (m v : Mem) (i : ℕ) :
    write (copied dst m v i) (dst+i) (v i) = copied dst m v (i+1) := by
  funext a
  by_cases ha : a = dst+i
  · subst a
    simp [write,copied,show dst ≤ dst+i by omega,show dst+i < dst+(i+1) by omega]
  · have he : (dst ≤ a ∧ a < dst+i) ↔ dst ≤ a ∧ a < dst+(i+1) := by omega
    simp only [write,ha,↓reduceIte,copied,he]

def dump (d : ℕ) : Cmd :=
  .repeatN (reg (d+3))
    (.store (op .add (reg (d+3)) (reg 0)) (fetch (d+1) (reg 0)))

theorem dump_ok (R : Room B w t T P) (H : Header d w t s) (S : State B w t n z v m)
    (hn : n ≤ T) (hd : s (d+2) = dst) (hl : s (d+3) = len)
    (he : dst+len=t) (hL : len ≤ B) :
    ∃ m', Cmd.Runs m s P ((len+1)*(2*fee w)) m' (dump d) ∧
      (∀ i<len, m' (dst+i) = v i) ∧ (∀ a, a<dst ∨ t ≤ a → m' a = m a) := by
  let f := copied dst m v
  have e (i : ℕ) (hi : i ≤ len) :
      ∀ a, t ≤ a → a < block w t (n+1) → f i a = m a := by
    intro a ha _
    simp only [f,copied,show ¬ (dst ≤ a ∧ a < dst+i) by omega,↓reduceIte]
  have ht : t ≤ P := (base_lt_block w t (T+1)).le.trans R.space
  have hp : B ≤ P := R.word
  have start : Runs m s P 1 len (reg (d+3)) := by
    simpa only [hl] using (reg_ok m (d+3) (show s (d+3) ≤ P by rw [hl]; omega))
  have body (i : ℕ) (hi : i < len) :
      Cmd.Runs (f i) (push s i) P (fee w+5) (f (i+1))
        (.store (op .add (reg (d+3)) (reg 0)) (fetch (d+1) (reg 0))) := by
    have hiB : i ≤ B := (Nat.le_of_lt hi).trans hL
    have hdst : (push s i) (d+3) = dst := hd
    have A : Runs (f i) (push s i) P 3 (dst+i) (op .add (reg (d+3)) (reg 0)) := by
      have h₁ := reg_ok (f i) (d+3)
        (show (push s i) (d+3) ≤ P by rw [hdst]; omega)
      have h₂ := reg_ok (f i) 0 (show (push s i) 0 ≤ P from hiB.trans hp)
      simpa only [hdst,show (push s i) 0=i from rfl,Op.run,Op.time] using
        (op_ok .add h₁ h₂ (show Op.add.run ((push s i) (d+3)) ((push s i) 0) ≤ P by
          change (push s i) (d+3) + i ≤ P
          rw [hdst]
          omega))
    have V : Runs (f i) (push s i) P (1+fee w) (v i) (fetch (d+1) (reg 0)) := by
      have F := fetch_ok R (H.push i) (S.toLayout.keep (e i hi.le)) hn
        (reg_ok (f i) 0 (show (push s i) 0 ≤ P from hiB.trans hp)) hiB
      change Runs (f i) (push s i) P (1+fee w) (readAt w t (f i) i) (fetch (d+1) (reg 0)) at F
      rw [S.toLayout.readAt_eq (e i hi.le) i, S.reads i hiB] at F
      exact F
    have C := Cmd.store_ok A V
    rw [copied_step dst m v i] at C
    exact C.mono (by omega)
  have C := Cmd.repeat_ok start f (copied_zero dst m v) body
  have hf : 8 ≤ fee w := by
    have hw : 0 < (w+1)^2 := by positivity
    unfold fee
    omega
  have hh := Nat.mul_le_mul_left len (show fee w+8 ≤ 2*fee w by omega)
  have C' : Cmd.Runs m s P ((len+1)*(2*fee w)) (f len) (dump d) :=
    C.mono (by nlinarith only [hh,hf])
  refine ⟨f len,C',?_,?_⟩
  · intro i hi
    have hh : dst ≤ dst+i ∧ dst+i < dst+len := by omega
    simp [f,copied,hh]
  · intro a ha
    simp only [f,copied,show ¬ (dst ≤ a ∧ a < dst+len) by omega,↓reduceIte]

end BSV2.RAM.Directory




