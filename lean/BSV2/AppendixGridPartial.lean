import BSV2.AppendixGridWork

/-!
The active output is precisely the selected operator already used by
the paper's algebraic chain. This formulation extends unrepresented
rows by zero and includes the transposed *matrix* direction.
-/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
variable {z : Address I → V b L} {p : Bool} {y₀ : ℕ}
variable {P : Bank.Plan b} {R : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {X : Coding.Cell I e → V b L} {A : PowerVec (ZMod b) E e}
variable {J : Finset (Fin G)} {S : Finset (Address I)} {C₀ l q : ℕ} {α : ℝ}

def selectedAction (Q : Pairs I) (J : Finset (Fin G)) (S : Finset (Address I))
    (A : PowerVec (ZMod b) E e) (p : Bool) (X : Coding.Cell I e → V b L)
    (i : Coding.Cell I e) : V b L :=
  let M := A.expandMatrix (partialOp (pairFamily Q) J)
  fun l => Coding.selected (if p then M.transpose else M) (Coding.strip e S)
    (fun c => X c l) i

theorem selected_inside (Q : Pairs I) (J : Finset (Fin G)) (S : Finset (Address I))
    (A : PowerVec (ZMod b) E e) (p : Bool) (X : Coding.Cell I e → V b L)
    (i : Coding.Cell I e) (hi : i.1 ∈ S) :
    selectedAction Q J S A p X i = action (SparseCount.restrict Q J) A p X i := by
  funext l
  simp only [selectedAction,Coding.selected,Coding.strip_mem,hi,ite_true,partial_pair,action,matrix]

theorem selected_outside (Q : Pairs I) (J : Finset (Fin G)) (S : Finset (Address I))
    (A : PowerVec (ZMod b) E e) (p : Bool) (X : Coding.Cell I e → V b L)
    (i : Coding.Cell I e) (hi : i.1 ∉ S) :
    selectedAction Q J S A p X i = 0 := by
  funext l
  simp only [selectedAction,Coding.selected,Coding.strip_mem,hi,ite_false,Pi.zero_apply]

theorem packed_restrict (C : Radix.Letters I) (Q : Pairs I)
    (hs : eligible S J)
    (hx : Packed (Layout.restrictTo C Q hs) m u
      (action (Layout.restrictTo C Q hs).pairs A p X)) :
    Packed (Layout.restrictTo C Q hs) m u (selectedAction Q J S A p X) := by
  intro j x
  dsimp only
  rw [selected_inside Q J S A p X (x.val,j) x.property]
  exact hx j x

theorem partial_ok [NeZero b] (C : Radix.Letters I) (Q : Pairs I) (hs : eligible S J)
    (env : Room P (Layout.restrictTo C Q hs) B L e o u a R)
    (hp : P.Sound) (s : Mem) (p : Bool) (hr : P.ready m)
    (hl : Ledger (Layout.restrictTo C Q hs) m o)
    (A : PowerVec (ZMod b) E e) (hx : Packed (Layout.restrictTo C Q hs) m u X) :
    ∃ w, Cmd.Runs m (runRegs s e L P.base o u a p) B
        (8+135*e*S.card+shearWork e P.unitTime Q J S) w (active P.driver) ∧
      Bank.Protect a (S.card+R) u (e*S.card) m w ∧ P.ready w ∧
      Ledger (Layout.restrictTo C Q hs) w o ∧
      Packed (Layout.restrictTo C Q hs) w u (selectedAction Q J S A p X) := by
  obtain ⟨w,hw,hk,hr',hl',hy⟩ := active_ok env hp s p hr hl A hx
  exact ⟨w,hw.mono (partial_charge P C Q e hs),hk,hr',hl',packed_restrict C Q hs hy⟩

end BSV2.Appendix.Gen.Emit.Grid
