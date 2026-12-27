import BSV2.GenTickPaired
import BSV2.OddAxis

/-! Pointwise matrix multiplication for two synchronised banks,
including a diagonal update on just the first bank. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

open Matrix
variable [∀ x, Fintype (I x)] {c : A → ℕ}
  {M N M' N' : ∀ x, Matrix (I x) (I x) (AdjoinRoot (Q x))}

def Banks (D : Book Γ I) (E : Ext Γ Q) (n c : A → ℕ)
    (M N : ∀ x, Matrix (I x) (I x) (AdjoinRoot (Q x))) :=
  Room (D.sum D) E n c (fun x => either (M x).mulVec (N x).mulVec)

theorem Banks.mul (h : Banks D E n c M N) (k : Banks D E m c M' N')
    (cn : Calc Γ n := by exact .const _) :
    Banks D E (fun x => n x+m x) c (fun x => M' x*M x) (fun x => N' x*N x) := by
  apply (Room.seq h k cn).congr
  intro x v i
  have he (P R : Matrix (I x) (I x) (AdjoinRoot (Q x))) :
      P.mulVec ∘ R.mulVec=(P*R).mulVec := by
    funext a
    exact Matrix.mulVec_mulVec _ _ _
  rw [either_comp,he,he]

theorem Banks.change (h : Banks D E n c M N) (e : ∀ x, M x=M' x) (v : ∀ x, N x=N' x) :
    Banks D E n c M' N' := (funext e : M=M') ▸ (funext v : N=N') ▸ h

theorem Banks.diagonal [Fact (1<b)] [∀ x, DecidableEq (I x)]
    {w : ∀ x, I x → AdjoinRoot (Q x)} (hw : D.Values E w) (c : A → ℕ) :
    Banks D E (fun _ => 1) c (fun x => Matrix.diagonal (w x)) (fun _ => 1) := by
  have h : Tape D E (fun _ => 1) (fun x => (Matrix.diagonal (w x)).mulVec) :=
    (Tape.scale hw).congr fun _ _ _ => (Matrix.mulVec_diagonal ..).symm
  have v : Tape D E (fun _ => 1)
      (fun x => (1 : Matrix (I x) (I x) (AdjoinRoot (Q x))).mulVec) :=
    (Tape.idle D E (fun _ => 1)).congr fun _ a i => congrFun (one_mulVec a).symm i
  exact (h.join v).inplace c

theorem Banks.release [∀ x, DecidableEq (I x)] (h : Banks D E n c M (fun _ => 1))
    (hc : ∀ x, D.size x+D.size x ≤ c x) :
    Room D E n c (fun x => (M x).mulVec) := by
  apply Room.release (U:=D) _ hc
  apply Room.congr h
  intro x a i
  have hu : (1:Matrix (I x) (I x) (AdjoinRoot (Q x))).mulVec = id := funext one_mulVec
  rw [hu]

end BSV2.RAM.Gen
