import BSV2.DirectoryBasic
import BSV2.RAMArrays

/-! The initial directory clears the head and the empty record in one pass.
All memory outside that interval remains unchanged. -/
namespace BSV2.RAM.Directory
open Expr
variable {B w t T P d : ℕ} {z m s : Mem}

theorem zero_state (ha : ArrayAt m t (w+3) (fun _ => 0))
    (hk : Keeps t (w+3) z m) : State B w t 0 z 0 m := by
  have hzero (i : ℕ) (hi : i < w+3) : m (t+i) = 0 := ha i hi
  have hh : m t = 0 := by simpa using hzero 0 (by omega)
  have hkey : m (block w t 0) = 0 := by simpa [block] using hzero 1 (by omega)
  have hv : m (block w t 0+1) = 0 := by
    rw [show block w t 0+1 = t+2 by simp [block]]
    exact hzero 2 (by omega)
  have hl (i : ℕ) (hi : i < w) : m (block w t 0+2+i) = 0 := by
    rw [show block w t 0+2+i = t+(3+i) by simp [block]; omega]
    exact hzero (3+i) (by omega)
  have hw (x i : ℕ) (hi : i ≤ w) : walk w t m x i = 0 := by
    induction i with
    | zero => exact hh
    | succ i ih =>
      rw [walk, ih (by omega)]
      unfold child
      split
      · rfl
      · exact hl i (by omega)
  refine ⟨⟨hh,?_,?_,?_⟩,?_,?_⟩
  · intro j hj
    have : j = 0 := by omega
    subst j
    rw [hkey]
    exact Nat.zero_le _
  · intro j hj
    have : j = 0 := by omega
    subst j
    rw [hv]
    exact Nat.zero_le _
  · intro j hj i hi
    have : j = 0 := by omega
    subst j
    rw [hl i hi]
  · intro x _
    rw [readAt, hw x w le_rfl, hv]
    rfl
  · intro a ha'
    apply hk
    have hb : block w t (0+1) = t+(w+3) := by simp [block]; omega
    rw [hb] at ha'
    exact ha'

def start (d : ℕ) : Cmd :=
  .save (op .add (reg d) (lit 3)) (.save (reg (d+2)) (zeros 0 1))

theorem start_ok (R : Room B w t T P) (H : Header d w t s) (z : Mem) :
    ∃ m, Cmd.Runs z s P (fee w) m (start d) ∧ State B w t 0 z 0 m := by
  have hspace : t+(w+3) ≤ P := by
    have h := R.space
    unfold block at h
    have h' : w+2 ≤ (T+1)*(w+2) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hcnt : Expr.Runs z s P 3 (w+3) (op .add (reg d) (lit 3)) :=
    add_ok (slot_ok z d H.width (by omega)) (lit_ok z s (by omega)) (by omega)
  have hbase : Expr.Runs z (push s (w+3)) P 1 t (reg (d+2)) :=
    slot_ok z (d+2) (show push s (w+3) (d+2) = t from H.base) (by omega)
  obtain ⟨m,hm,hk,ha⟩ := zeros_ok z (s:=push (push s (w+3)) t)
    (i:=0) (j:=1) (a:=t) (N:=w+3) rfl rfl hspace
  have hr := Cmd.save_ok hcnt (Cmd.save_ok hbase hm)
  refine ⟨m,?_,zero_state ha hk⟩
  change Cmd.Runs z s P (fee w) m
    (Cmd.save (op .add (reg d) (lit 3)) (Cmd.save (reg (d+2)) (zeros 0 1)))
  exact hr.mono (by unfold fee; nlinarith)

end BSV2.RAM.Directory