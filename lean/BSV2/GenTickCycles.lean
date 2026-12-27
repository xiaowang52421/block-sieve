import BSV2.GenTickRequest

/-! Flatten a variable number of uniform stages into a directly
addressable clock. Each row is recovered by quotient and remainder. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

theorem run_split {T X : Type} [CommRing T] (p : ℕ → Tick T X) (r s : ℕ) :
    Sync.run p (r+s) = Sync.run (fun j => p (r+j)) s ∘ Sync.run p r := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← Nat.add_assoc,Sync.run,ih,Sync.run]
    rfl

namespace Request
variable {p : ∀ u : Request n, ℕ → Tick (AdjoinRoot (Q u.1)) (I u.1)}

noncomputable def flat (m : A → ℕ) (p : ∀ u : Request n, ℕ → Tick (AdjoinRoot (Q u.1)) (I u.1))
    (x : A) (a : ℕ) : Tick (AdjoinRoot (Q x)) (I x) :=
  if h : a/m x<n x then p ⟨x,⟨a/m x,h⟩⟩ (a%m x) else Tick.idle _ _

theorem issue (h : Issued (D.scope (into Γ n)) (E.scope (into Γ n))
    (fun u => m u.1) p) (cm : Calc Γ m) (hm : ∀ x, 0<m x) :
    Issued D E (fun x => n x*m x) (flat m p) := by
  intro B Δ f t a ca ha i hi
  have e y := (Nat.div_lt_iff_lt_mul (hm (f y))).mpr (ha y)
  have r := invoke (E:=E) h t (ca.quot (cm.scope t) (fun _ => hm _)) e
    (ca.rem (cm.scope t) (fun _ => hm _)) (fun _ => Nat.mod_lt _ (hm _)) hi
  exact r.congr (fun y => by simp only [flat,dite_eq_left (e y)]) (fun _ => rfl)

theorem segment (m : A → ℕ) (hm : ∀ x, 0<m x)
    (p : ∀ u : Request n, ℕ → Tick (AdjoinRoot (Q u.1)) (I u.1)) (x : A) (j : Fin (n x)) :
    Sync.run (fun a => flat m p x (j.val*m x+a)) (m x) = Sync.run (p ⟨x,j⟩) (m x) := by
  apply run_equal
  intro a ha
  have h₁ : (j.val*m x+a)/m x=j.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (hm x),Nat.div_eq_of_lt ha,Nat.zero_add]
  have h₂ : (j.val*m x+a)%m x=a := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha]
  rw [flat,dite_eq_left (h₁.trans_lt j.isLt),h₂]
  have he : (⟨_,h₁.trans_lt j.isLt⟩ : Fin (n x)) = j := Fin.ext h₁
  rw [he]

end Request

theorem Tape.cycles {T : ∀ x, ℕ → Endo (AdjoinRoot (Q x)) (I x)}
    {step : ∀ u : Request n, Endo (AdjoinRoot (Q u.1)) (I u.1)}
    (cm : Calc Γ m) (hm : ∀ x, 0<m x)
    (h : Tape (D.scope (Request.into Γ n)) (E.scope (Request.into Γ n)) (fun u => m u.1) step)
    (e : ∀ x, T x 0 = id)
    (next : ∀ x (j : Fin (n x)), T x (j.val+1) = step ⟨x,j⟩ ∘ T x j.val) :
    Tape D E (fun x => n x*m x) (fun x => T x (n x)) := by
  obtain ⟨p,hp,ep⟩ := h
  refine ⟨_,Request.issue hp cm hm,fun x => ?_⟩
  suffices ∀ j ≤ n x, Sync.run (Request.flat m p x) (j*m x) = T x j from this _ le_rfl
  intro j hj
  induction j with
  | zero => rw [zero_mul,Sync.run,e]
  | succ j ih =>
    rw [Nat.succ_mul,run_split,ih (Nat.le_of_lt hj),Request.segment m hm p x ⟨j,hj⟩,ep]
    exact (next x ⟨j,hj⟩).symm

end BSV2.RAM.Gen
