import BSV2.GenTickChirpAdd

/-! Realise a matrix and its inverse on the two banks. The
intermediate negative update preserves the inverse direction exactly. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

open Matrix
variable [Fact (1<b)] [∀ x, Fintype (I x)] {c : A → ℕ}
  {M N : ∀ x, Matrix (I x) (I x) (AdjoinRoot (Q x))}

theorem Plus.paired [∀ x, DecidableEq (I x)]
    (ha : Plus D D E n c M) (hb : Plus D D E n c N) (cn : Calc Γ n)
    (h : ∀ x, M x*N x=1) (g : ∀ x, N x*M x=1) :
    Room (D.sum D) E (fun x => 3*n x+3) c
      (fun x => either (M x).mulVec (N x).mulVec) := by
  have ht : Room (D.sum D) E (fun _ => 1) c
      (fun x => turn (I x) (AdjoinRoot (Q x))) :=
    (Tape.move (s:=fun _ => Equiv.sumComm _ _) (Book.swap_sum D D)
      (((Elt.one E).neg.broadcast D).join ((Elt.one E).broadcast D))).inplace c
  have hu : Room (D.sum D) E n c (fun x => Sync.up (M x)) :=
    Room.transport (e:=fun _ => Equiv.sumComm _ _) ha (Book.swap_sum D D)
  have hl := hb.negative cn
  have ca := (Calc.const 1).add cn
  have cb := ca.add (cn.add (.const 2))
  have hh := ((ht.seq hu).seq hl ca).seq hu cb
  apply (hh.grow (m:=fun x => 3*n x+3) (fun _ => by omega) (cb.add cn)).congr
  intro x a i
  let y := a ∘ (Sum.inr : I x → I x ⊕ I x)
  let z := a ∘ (Sum.inl : I x → I x ⊕ I x)
  have ht₁ : turn _ _ a ∘ Sum.inl = -y := by funext j; simp [turn,y]
  have ht₂ : turn _ _ a ∘ Sum.inr = z := by funext j; simp [turn,z]
  have hu₁ : Sync.up (M x) (turn _ _ a) ∘ Sum.inl = -y + (M x).mulVec z := by
    change turn _ _ a ∘ Sum.inl + (M x).mulVec (turn _ _ a ∘ Sum.inr) = _
    rw [ht₁,ht₂]
  have hu₂ : Sync.up (M x) (turn _ _ a) ∘ Sum.inr = z := ht₂
  let v := increment (-(N x)) (Sync.up (M x) (turn _ _ a))
  have hl₁ : v ∘ Sum.inl = -y + (M x).mulVec z := hu₁
  have hl₂ : v ∘ Sum.inr = (N x).mulVec y := by
    change Sync.up (M x) (turn _ _ a) ∘ Sum.inr + (-(N x)).mulVec
      (Sync.up (M x) (turn _ _ a) ∘ Sum.inl) = _
    rw [hu₂,hu₁,neg_mulVec,mulVec_add,mulVec_neg,Matrix.mulVec_mulVec,g,one_mulVec]
    rw [neg_add,neg_neg,add_left_comm,add_neg_cancel,add_zero]
  cases i with
  | inr i => exact congrFun hl₂ i
  | inl i =>
    change (v ∘ Sum.inl + (M x).mulVec (v ∘ Sum.inr)) i = (M x).mulVec z i
    rw [hl₁,hl₂,Matrix.mulVec_mulVec,h,one_mulVec,add_comm (-y),add_assoc,neg_add_cancel,add_zero]

end BSV2.RAM.Gen
