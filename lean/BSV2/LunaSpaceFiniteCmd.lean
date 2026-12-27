import BSV2.LunaSpaceFiniteExpr

namespace BSV2.RAM.FiniteWords
open Trace
variable {B : ℕ}

def Sim {α β : Type} (R : α → β → Prop) (x : Trace α) (y : Trace β) :=
  R x.out y.out ∧ x.ticks = y.ticks ∧ x.peak = y.peak ∧ x.valid = y.valid

theorem sim_bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {x : Trace α} {y : Trace β} {f : α → Trace γ} {g : β → Trace δ}
    (h : Sim R x y)
    (hs : ∀ a b, R a b → (f a).peak ≤ B → Sim S (f a) (g b))
    (hb : (x.bind f).peak ≤ B) : Sim S (x.bind f) (y.bind g) := by
  obtain ⟨hr,ht,hp,hv⟩ := h
  obtain ⟨hr',ht',hp',hv'⟩ := hs _ _ hr ((le_max_right _ _).trans hb)
  exact ⟨hr',by simp only [Trace.bind,ht,ht'],by simp only [Trace.bind,hp,hp'],
    by simp only [Trace.bind,hv,hv']⟩

theorem loop_sim {α β : Type} {R : α → β → Prop}
    {f : ℕ → α → Trace α} {g : ℕ → β → Trace β} {z : α} {w : β}
    (h : ∀ i a b, R a b → (f i a).peak ≤ B → Sim R (f i a) (g i b))
    (hz : R z w) (k : ℕ) (hb : (loop f z k).peak ≤ B) :
    Sim R (loop f z k) (loop g w k) := by
  induction k with
  | zero => exact ⟨hz,rfl,rfl,rfl⟩
  | succ k ih =>
    have hk : (loop f z k).peak ≤ B := (le_max_left _ _).trans hb
    have hf : (f k (loop f z k).out).peak ≤ B :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hb)
    obtain ⟨hr,ht,hp,hv⟩ := ih hk
    obtain ⟨hr',ht',hp',hv'⟩ := h k _ _ hr hf
    exact ⟨hr',by simp only [loop,Trace.bind,Trace.pay,ht,ht'],
      by simp only [loop,Trace.bind,Trace.pay,hp,hp'],
      by simp only [loop,Trace.bind,Trace.pay,hv,hv',Bool.and_true]⟩

theorem expr_sim (e : Expr) (m n s : Mem) (hm : Agree B m n)
    (hb : (Expr.eval m s e).peak ≤ B) :
    Sim Eq (Expr.eval m s e) (Expr.eval n s e) := by
  rw [← expr_ext e m n hm s hb]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem cmd_sim (c : Cmd) (m n s : Mem) (hm : Agree B m n)
    (hb : (Cmd.eval m s c).peak ≤ B) :
    Sim (Agree B) (Cmd.eval m s c) (Cmd.eval n s c) := by
  induction c generalizing m n s with
  | skip => exact ⟨hm,rfl,rfl,rfl⟩
  | store a v =>
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    simp only [Cmd.eval] 
    apply sim_bind (B:=B) (expr_sim a m n s hm ha)
    · intro i j he hi
      subst j
      have hv : (Expr.eval m s v).peak ≤ B := by
        simp only [Trace.bind,Trace.pay] at hi
        omega
      apply sim_bind (B:=B) (expr_sim v m n s hm hv)
      · intro x y he hx
        subst y
        exact ⟨(fun l hl => by
          simp only [Trace.pay,write]
          split <;> rename_i he
          · rfl
          · exact hm _ hl),rfl,rfl,rfl⟩
      · exact hi
    · exact hb
  | seq c d ic id =>
    simp only [Cmd.eval]
    apply sim_bind (B:=B)
      (ic m n s hm ((le_max_left _ _).trans hb))
    · intro a b hab ha
      exact id a b s hab ha
    · exact hb
  | branch a c d ic id =>
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    simp only [Cmd.eval]
    apply sim_bind (B:=B) (expr_sim a m n s hm ha)
    · intro i j he hi
      subst j
      simp only [Trace.bind,Trace.pay]
      by_cases hz : i = 0
      · simp only [Trace.bind,Trace.pay,hz,ite_true] at hi ⊢
        obtain ⟨hr,ht,hp,hv⟩ := id m n s hm (by omega)
        exact ⟨hr,by simp [ht],by simp [hp],by simp [hv]⟩
      · simp only [Trace.bind,Trace.pay,hz,ite_false] at hi ⊢
        obtain ⟨hr,ht,hp,hv⟩ := ic m n s hm (by omega)
        exact ⟨hr,by simp [ht],by simp [hp],by simp [hv]⟩
    · exact hb
  | save a c ic =>
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    simp only [Cmd.eval]
    apply sim_bind (B:=B) (expr_sim a m n s hm ha)
    · intro i j he hi
      subst j
      obtain ⟨hr,ht,hp,hv⟩ := ic m n (push s i) hm (by
        simp only [Trace.bind,Trace.pay] at hi
        omega)
      exact ⟨hr,by simp [Trace.bind,Trace.pay,ht],
        by simp [Trace.bind,Trace.pay,hp],by simp [Trace.bind,Trace.pay,hv]⟩
    · exact hb
  | repeatN a c ic =>
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    simp only [Cmd.eval]
    apply sim_bind (B:=B) (expr_sim a m n s hm ha)
    · intro i j he hi
      subst j
      exact loop_sim (fun k x y hxy hk => ic x y (push s k) hxy hk) hm i hi
    · exact hb

end BSV2.RAM.FiniteWords


