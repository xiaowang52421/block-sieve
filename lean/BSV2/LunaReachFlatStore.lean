import BSV2.FlatBasic

/-! A store writes the relocated address and preserves all other words. -/
namespace BSV2.RAM.Flat
open Trace RAM.Expr
variable {d t B P : ℕ} {m v s r : Mem}

theorem store_sim_with
    (ht : ∀ {d t B P k x : ℕ} {m s r : Mem} {a : Expr}, t+B≤P → Env d t s r →
      Expr.Runs (atBase t m) s B k x a → Expr.Runs m r P (k*3) x (translate d a))
    {a b : Expr} (hB : t+B≤P) (h : Env d t s r) (he : atBase t m = v)
    (hq : Good B (Cmd.eval v s (.store a b)).ticks (Cmd.eval v s (.store a b)).out
      (Cmd.eval v s (.store a b))) :
    Sim B t P m (Cmd.eval v s (.store a b)) (Cmd.eval m r (relocate d (.store a b))) := by
  subst v
  let A := Expr.eval (atBase t m) s a
  let C := Expr.eval (atBase t m) s b
  have hpa : A.peak≤B := (le_max_left _ _).trans hq.2.2.1
  have hpc : C.peak≤B :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hq.2.2.1
  have hv : (A.valid && C.valid) = true := by
    simpa only [A,C,Cmd.eval,Trace.bind,Trace.pay,Bool.and_true] using hq.2.2.2
  have hv' : A.valid = true ∧ C.valid = true := by simpa only [Bool.and_eq_true] using hv
  have ha : Expr.Runs (atBase t m) s B A.ticks A.out a :=
    ⟨rfl,le_rfl,hpa,hv'.1⟩
  have hc : Expr.Runs (atBase t m) s B C.ticks C.out b :=
    ⟨rfl,le_rfl,hpc,hv'.2⟩
  have haddr : t + A.out ≤ P := by have := Expr.result_le ha; omega
  have hbase := slot_ok m d h.base (show t≤P by omega)
  have hwrite := Cmd.store_ok (add_ok hbase (ht hB h ha) haddr) (ht hB h hc)
  refine ⟨write m (t+A.out) C.out,?_,?_,?_⟩
  · exact hwrite.mono (by
      simp only [Cmd.eval,Trace.bind,Trace.pay]
      dsimp only [A,C]
      omega)
  · funext i
    simp only [atBase,write,Cmd.eval,Trace.bind,Trace.pay]
    have heq : t+i = t+A.out ↔ i=A.out := by omega
    change (if t+i = t+A.out then C.out else m (t+i)) =
      (if i=A.out then C.out else m (t+i))
    simp only [heq]
  · intro i hi
    have hn : i ≠ t+A.out := by have := Expr.result_le ha;omega
    simp only [write,hn,ite_false]

theorem store_sim
    (ht : ∀ {d t B P k x : ℕ} {m s r : Mem} {a : Expr}, t+B≤P → Env d t s r →
      Expr.Runs (atBase t m) s B k x a → Expr.Runs m r P (k*3) x (translate d a))
    {d t B P : ℕ} {m s r : Mem} {a b : Expr} (hB : t+B≤P) (h : Env d t s r)
    (hq : Good B (Cmd.eval (atBase t m) s (.store a b)).ticks
      (Cmd.eval (atBase t m) s (.store a b)).out (Cmd.eval (atBase t m) s (.store a b))) :
    Sim B t P m (Cmd.eval (atBase t m) s (.store a b)) (Cmd.eval m r (relocate d (.store a b))) :=
  store_sim_with ht hB h rfl hq

end BSV2.RAM.Flat

