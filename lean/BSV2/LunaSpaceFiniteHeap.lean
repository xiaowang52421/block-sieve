import BSV2.LunaSpaceFiniteCmd

namespace BSV2.RAM.FiniteWords
open Trace
variable {B : ℕ}

def Heap (B : ℕ) (orig m : Mem) :=
  (∀ a, a ≤ B → m a ≤ B) ∧ (∀ a, B < a → m a = orig a)

theorem heap_write {orig m : Mem} (h : Heap B orig m) {i v : ℕ}
    (hi : i ≤ B) (hv : v ≤ B) : Heap B orig (write m i v) := by
  constructor
  · intro a ha
    unfold write
    split
    · exact hv
    · exact h.1 _ ha
  · intro a ha
    rw [write,ite_eq_right (by omega : a ≠ i)]
    exact h.2 _ ha

theorem loop_heap {α : Type} {f : ℕ → α → Trace α} {z : α}
    {P : α → Prop} (hz : P z)
    (hs : ∀ i v, P v → (f i v).peak ≤ B → P (f i v).out)
    (k : ℕ) (hb : (loop f z k).peak ≤ B) : P (loop f z k).out := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    have hk : (loop f z k).peak ≤ B := (le_max_left _ _).trans hb
    have hf : (f k (loop f z k).out).peak ≤ B :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hb)
    exact hs k _ (ih hk) hf

theorem cmd_heap (c : Cmd) (orig m s : Mem) (hm : Heap B orig m)
    (hb : (Cmd.eval m s c).peak ≤ B) : Heap B orig (Cmd.eval m s c).out := by
  induction c generalizing m s with
  | skip => exact hm
  | store a v =>
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    have hv : (Expr.eval m s v).peak ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
    exact heap_write hm ((expr_out_le a m s).trans ha) ((expr_out_le v m s).trans hv)
  | seq c d ic id =>
    have hc : (Cmd.eval m s c).peak ≤ B := (le_max_left _ _).trans hb
    have hd : (Cmd.eval (Cmd.eval m s c).out s d).peak ≤ B := (le_max_right _ _).trans hb
    exact id _ _ (ic _ _ hm hc) hd
  | branch a c d ic id =>
    by_cases hz : (Expr.eval m s a).out = 0
    · have hd : (Cmd.eval m s d).peak ≤ B := by
        simp only [Cmd.eval,Trace.bind,Trace.pay,hz,ite_true] at hb
        omega
      simpa only [Cmd.eval,Trace.bind,Trace.pay,hz,ite_true] using id _ _ hm hd
    · have hc : (Cmd.eval m s c).peak ≤ B := by
        simp only [Cmd.eval,Trace.bind,Trace.pay,hz,ite_false] at hb
        omega
      simpa only [Cmd.eval,Trace.bind,Trace.pay,hz,ite_false] using ic _ _ hm hc
  | save a c ic =>
    have hc : (Cmd.eval m (push s (Expr.eval m s a).out) c).peak ≤ B := by
      simp only [Cmd.eval,Trace.bind,Trace.pay] at hb
      omega
    exact ic _ _ hm hc
  | repeatN a c ic =>
    have hl : (loop (fun i v => Cmd.eval v (push s i) c) m (Expr.eval m s a).out).peak ≤ B :=
      (le_max_right _ _).trans hb
    exact loop_heap hm (fun i v hv hi => ic _ _ hv hi) _ hl

theorem runs_heap {m s w : Mem} {c : Cmd} {t : ℕ}
    (hm : ∀ a, a ≤ B → m a ≤ B) (h : Cmd.Runs m s B t w c) :
    (∀ a, a ≤ B → w a ≤ B) ∧ (∀ a, B < a → w a = m a) := by
  have hh := cmd_heap c m m s ⟨hm,fun _ _ => rfl⟩ h.2.2.1
  rw [h.1] at hh
  exact hh

end BSV2.RAM.FiniteWords

