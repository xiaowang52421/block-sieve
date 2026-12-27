import BSV2.GenTickEntry

/-! Concatenation selects the correct generating routine at run time.
Tail padding costs ordinary idle ticks and uses no advice. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

namespace Tape

theorem seq (h : Tape D E n F) (k : Tape D E m G) (cn : Calc Γ n := by exact .const _) :
    Tape D E (fun x => n x+m x) (fun x => G x ∘ F x) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := k
  refine ⟨fun x => Sync.append (n x) (p x) (q x),?_,fun x => ?_⟩
  · intro B Δ f t a ca ha i hi
    apply Entry.cases (ca.less (cn.scope t))
    · intro C Θ g u e
      exact (hp (t.trans u) (ca.scope u) e (hi.scope u)).congr
        (fun z => (ite_eq_left (e z)).symm) (fun _ => rfl)
    intro C Θ g u e
    have l (z : C) : a (g z)-n (f (g z)) < m (f (g z)) := by
      have : a (g z) < n (f (g z))+m (f (g z)) := ha (g z)
      have := e z
      omega
    exact (hq (t.trans u) ((ca.sub (cn.scope t)).scope u) l (hi.scope u)).congr
      (fun z => (ite_eq_right (e z)).symm) (fun _ => rfl)
  rw [Sync.run_append,ep,eq]

theorem idle [Fact (1<b)] (D : Book Γ I) (E : Ext Γ Q) (n : A → ℕ) :
    Tape D E n (fun _ => id) := by
  refine ⟨fun _ _ => Tick.idle _ _,?_,fun x => ?_⟩
  · intro B Δ f t a _ _ i hi
    exact ⟨hi,.one _,.none _⟩
  induction n x with
  | zero => rfl
  | succ j ih =>
    rw [Sync.run,ih]
    exact funext fun _ => Tick.idle_act _

theorem grow [Fact (1<b)] (h : Tape D E n F) (hn : ∀ x, n x≤m x)
    (cn : Calc Γ n := by exact .const _) : Tape D E m F := by
  have r := h.seq (idle D E (fun x => m x-n x)) cn
  have e : (fun x => n x+(m x-n x)) = m := funext fun x => Nat.add_sub_of_le (hn x)
  rw [e] at r
  exact r

theorem duration (h : Tape D E n F) (e : ∀ x, n x=m x) : Tape D E m F :=
  (funext e : n=m) ▸ h

end Tape

end BSV2.RAM.Gen
