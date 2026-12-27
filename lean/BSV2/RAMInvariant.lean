import BSV2.RAMArithmetic

/-! A variable-cost loop rule. It requires an invariant only for the
memory states actually reached. The bound sums the costs of all visits. -/
namespace BSV2.RAM
open Trace Finset
variable {B k t u x : ℕ} {m s m' : Mem}

namespace Trace
theorem loop_invariant {α : Type} {step : ℕ → α → Trace α} {z : α}
    (P : ℕ → α → Prop) (T : ℕ → ℕ) (hz : P 0 z) (hk : k ≤ B)
    (hs : ∀ i < k, ∀ v, P i v → ∃ w, Good B (T i) w (step i v) ∧ P (i+1) w) :
    ∃ v, Good B (2+∑ i ∈ range k, (T i+3)) v (loop step z k) ∧ P k v := by
  induction k with
  | zero => exact ⟨z,by simp only [loop,range_zero,sum_empty,Nat.add_zero]; exact good_pay _ (Nat.zero_le B) _,hz⟩
  | succ k ih =>
    obtain ⟨v,hv,hpi⟩ := ih (by omega) (fun i hi => hs i (by omega))
    obtain ⟨w,hw,hpn⟩ := hs k (Nat.lt_succ_self k) v hpi
    refine ⟨w,?_,hpn⟩
    rw [loop,sum_range_succ,← Nat.add_assoc]
    exact hv.bind (hw.bind (good_pay _ hk _))
end Trace

namespace Cmd
variable {a : Expr} {c d : Cmd}

theorem yes_ok (ha : Expr.Runs m s B t x a) (hx : x ≠ 0)
    (hc : Runs m s B u m' c) (d : Cmd) : Runs m s B (t+(1+u)) m' (branch a c d) := by
  unfold Runs
  rw [eval]
  apply ha.bind
  apply (good_pay () (Nat.zero_le B) 1).bind
  rwa [ite_eq_right hx]

theorem no_ok (ha : Expr.Runs m s B t 0 a) (c : Cmd) (hd : Runs m s B u m' d) :
    Runs m s B (t+(1+u)) m' (branch a c d) := by
  unfold Runs
  rw [eval]
  apply ha.bind
  apply (good_pay () (Nat.zero_le B) 1).bind
  exact hd

theorem repeat_inv (ha : Expr.Runs m s B t k a) (P : ℕ → Mem → Prop)
    (T : ℕ → ℕ) (hz : P 0 m)
    (hs : ∀ i < k, ∀ v, P i v → ∃ w, Runs v (push s i) B (T i) w c ∧ P (i+1) w) :
    ∃ w, Runs m s B (t+(2+∑ i ∈ range k, (T i+3))) w (repeatN a c) ∧ P k w := by
  obtain ⟨w,hw,hp⟩ := loop_invariant (step:=fun i v => eval v (push s i) c)
    P T hz (Expr.result_le ha) hs
  refine ⟨w,?_,hp⟩
  unfold Runs
  rw [eval]
  exact ha.bind hw

theorem repeat_const (ha : Expr.Runs m s B t k a) (P : ℕ → Mem → Prop) (hz : P 0 m)
    (hs : ∀ i < k, ∀ v, P i v → ∃ w, Runs v (push s i) B u w c ∧ P (i+1) w) :
    ∃ w, Runs m s B (t+(2+k*(u+3))) w (repeatN a c) ∧ P k w := by
  simpa only [sum_const,card_range,smul_eq_mul] using repeat_inv ha P (fun _ => u) hz hs

end Cmd
end BSV2.RAM
