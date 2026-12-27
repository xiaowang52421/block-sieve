import BSV2.AppendixGridRestore

/-! One two-phase scan for a paired layer. The first phase acts on
J in the full physical grid. The second acts on the complementary
axes in the selected set. For the transposed matrix we use the
opposite tensor factorization, so the same physical order is valid. -/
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
variable {J : Finset (Fin G)} {S : Finset (Address I)}
namespace Sweep
open Moves
variable {o₁ o₂ : ℕ} {f : ℕ}

noncomputable abbrev front (C : Radix.Letters I) (Q : Pairs I) (J : Finset (Fin G)) :=
  Layout.restrictTo C Q (eligible_all J)

noncomputable abbrev rear (C : Radix.Letters I) (Q : Pairs I) (hs : eligible S (Jᶜ)) :=
  Layout.restrictTo C Q hs

def result (Q : Pairs I) (S : Finset (Address I)) (A : PowerVec (ZMod b) E e)
    (p : Bool) (X : Coding.Cell I e → V b L) (i : Coding.Cell I e) : V b L :=
  fun l => Coding.selected (matrix Q A p) (Coding.strip e S) (fun c => X c l) i

theorem zero_off (Q : Pairs I) (S : Finset (Address I)) (A : PowerVec (ZMod b) E e)
    (p : Bool) (X : Coding.Cell I e → V b L) (i : Coding.Cell I e) (hi : i.1 ∉ S) :
    result Q S A p X i = 0 := by
  funext l
  simp only [result,Coding.selected,Coding.strip_mem,hi,ite_false,Pi.zero_apply]

theorem split_action (Q : Pairs I) (J : Finset (Fin G)) (S : Finset (Address I))
    (A : PowerVec (ZMod b) E e) (p : Bool) (X : Coding.Cell I e → V b L) :
    selectedAction Q Jᶜ S A p (action (SparseCount.restrict Q J) A p X) =
      result Q S A p X := by
  funext i l
  cases p
  · simp only [selectedAction,result,action,matrix,Coding.selected,Bool.false_eq_true,
      ite_false,← partial_pair,Matrix.mulVec_mulVec]
    rw [product_split (pairFamily Q) J,A.expand_mul]
  · simp only [selectedAction,result,action,matrix,Coding.selected,ite_true,
      ← partial_pair,Matrix.mulVec_mulVec]
    rw [product_flip (pairFamily Q) J,A.expand_mul,Matrix.transpose_mul]

structure Stored (C : Radix.Letters I) (Q : Pairs I) (hs : eligible S Jᶜ)
    (m : Mem) (o₁ o₂ v a : ℕ) : Prop where
  front : Ledger (Sweep.front C Q J) m o₁
  rear : Ledger (Sweep.rear C Q hs) m o₂
  mapping : Mapping (Sweep.rear C Q hs) m v a

theorem Stored.transfer {hs : eligible S Jᶜ} (hx : Stored C Q hs m o₁ o₂ v a)
    (ho₁ : o₁+storage (total I) ≤ u) (ho₂ : o₂+storage (total I) ≤ u)
    (ha : a+mapSize (total I) ≤ u) (hk : ∀ i < u, w i=m i) :
    Stored C Q hs w o₁ o₂ v a :=
  ⟨hx.front.transfer (fun i _ hi => hk i (hi.trans_le ho₁)),
    hx.rear.transfer (fun i _ hi => hk i (hi.trans_le ho₂)),
    hx.mapping.transfer (fun i hi => hk i (hi.trans_le ha))⟩

omit [∀ i, DecidableEq (I i)] in
theorem front_volume (C : Radix.Letters I) (Q : Pairs I) (J : Finset (Fin G)) :
    (front C Q J).V=total I := all_size rfl

omit [∀ i, DecidableEq (I i)] in
theorem rear_volume (C : Radix.Letters I) (Q : Pairs I) (hs : eligible S Jᶜ) :
    (rear C Q hs).V=S.card := rfl

end Sweep
end BSV2.Appendix.Gen.Emit.Grid
