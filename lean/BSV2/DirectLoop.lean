import BSV2.DirectPost

/-! End-to-end execution of a direct exceptional product. The same
Done predicate is used for the packet and the direct branches. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle Expr Finset
open Boundary (tau)
open Prefix (capacity Account total)
variable {n b v D B a r w x y W : ℕ} {m : Mem} {F G : ℕ → ZMod b} {mode : Bool}

def exceptional (mode : Bool) (b : ℕ) : Cmd :=
  .seq (.repeatN (reg 1) (scalarStep mode b)) (.store (reg 14) (outerE mode b))

def exceptionalTime (n v : ℕ) := 3+tau v*(directStepTime n v+3)+16+coeffTime n v

theorem Site.exceptional_ok [NeZero b] (z : Site n b D a r w B)
    (d : Data mode n v D x y a r F G m) (hv : v ∈ Boundary.V n n.sqrt W) (s : Mem) :
    ∃ u, Cmd.Runs m (sample s n b v D x y a r w) B (exceptionalTime n v) u (exceptional mode b) ∧
      Done n v a w F G m u := by
  let f := sample s n b v D x y a r w
  have hp := z.asPage d hv
  have hb := hp.small
  have ht : tau v ≤ n := (Nat.card_divisors_le_self v).trans hp.le
  let I (j : ℕ) (u : Mem) := Keeps a (capacity n) m u ∧ Account b n a u ∧
    ∀ t ≤ n.sqrt, total b n a u t =
      total b n a m t + ∑ i ∈ range j, oneTerm v F G (divisor v i) t
  have h₀ : I 0 m := ⟨fun _ _ => rfl,d.table,fun _ _ => by simp⟩
  have step (j : ℕ) (hj : j < tau v) (u : Mem) (hu : I j u) :
      ∃ g, Cmd.Runs u (push f j) B (directStepTime n v) g (scalarStep mode b) ∧ I (j+1) g := by
    obtain ⟨g,G',hg,ht',he⟩ := z.scalarStep_ok (z.preserve d hv hu.1 hu.2.1) hv hj s
    refine ⟨g,G',hu.1.trans hg,ht',fun t h => ?_⟩
    rw [he t h,hu.2.2 t h,sum_range_succ,add_assoc]
  have T := slot_ok m 1 (s:=f) (x:=tau v) rfl (by omega : tau v≤B)
  obtain ⟨u,U,hu,ha,he⟩ := Cmd.repeat_const T I h₀ step
  have V := z.outer_ok (z.preserve d hv hu ha) hv s
  have A := slot_ok u 14 (s:=f) (x:=w) rfl z.bounds.2.1
  have H := save_first u w n (dirMul F G v).val
  have h := Prefix.account_fixed ha H z.cells
  refine ⟨_,(Cmd.seq_ok U (Cmd.store_ok A V)).mono (by unfold exceptionalTime; omega),
    ((Twin.refl m a (capacity n) w (scratchSize n)).left hu).right H,
    h.1,ite_eq_left rfl,fun t ht' => ?_⟩
  rw [h.2,he t ht',all_terms hp.pos]

theorem exceptional_le (n : ℕ) (hv : 0<v) :
    exceptionalTime n v ≤ 600*H n^2*tau v^2 := by
  have hp := Boundary.tau_pos hv
  have hl := height_pos n
  have ht : tau v ≤ tau v^2 := Nat.le_self_pow (by decide) _
  have ht' : 1 ≤ tau v^2 := hp.trans_le ht
  have hh : 1 ≤ H n^2 := Nat.pow_pos hl
  have hh' := Nat.le_mul_of_pos_left (tau v^2) hh
  have hd := direct_time n
  have h₁ := Nat.mul_le_mul hd ht
  have h₂ := Nat.mul_le_mul_right (tau v^2) hd
  unfold exceptionalTime directStepTime coeffTime
  linarith only [h₁,h₂,ht,ht',hh']

theorem exceptional_sum (l : Large n b) (hw : n.sqrt ≤ W) :
    (∑ v ∈ Boundary.exceptions n n.sqrt W (H n) (ell n), exceptionalTime n v) ≤ 59400*W := by
  have hx := Boundary.exceptions_cost_le (n:=n) (m:=n.sqrt) (H:=H n) (ell:=ell n)
    rfl rfl rfl hw l.high
  calc
    _ ≤ 600*H n^2*(∑ v ∈ Boundary.exceptions n n.sqrt W (H n) (ell n), tau v^2) := by
      rw [mul_sum]
      exact sum_le_sum fun v hv => exceptional_le n (Boundary.v_pos (mem_sdiff.mp hv).1)
    _ ≤ _ := by rw [Nat.mul_assoc]; exact (Nat.mul_le_mul_left 600 hx).trans_eq (by ring)

end BSV2.RAM.Packets
