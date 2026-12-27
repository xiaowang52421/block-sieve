import BSV2.AppendixGridLaneCount

/-! Dense physical arrays for a family of r independent inputs.
No inactive lanes are required in the last word. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
namespace Batch
open Boundary Moves
variable {W : ℕ}

abbrev Packs (I : Fin G → Type) (b e r L : ℕ) :=
  ∀ i : Pack r L, Coding.Cell I e → V b (width r L i.val)

def base (u e N i : ℕ) := u+i*(e*N)
def span (r L e N : ℕ) := chunks r L*(e*N)

def Stored (C : Radix.Letters I) (m : Mem) (u : ℕ) (X : Packs I b e r L) :=
  ∀ i, Physical C m (base u e (total I) i.val) (X i)

theorem base_end (i : Pack r L) (u e N : ℕ) :
    base u e N i.val + e*N ≤ u+span r L e N := by
  rw [base,span,Nat.add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _

theorem base_order (u e N : ℕ) (hi : i<j) :
    base u e N i+e*N ≤ base u e N j := by
  rw [base,base,Nat.add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _

omit [∀ i, DecidableEq (I i)] in
theorem Stored.transfer {X : Packs I b e r L} (hx : Stored C m u X)
    (hk : ∀ i < span r L e (total I), w (u+i)=m (u+i)) : Stored C w u X := by
  intro i
  refine (hx i).transfer ?_
  intro j hj
  have hi := flat_lt i.isLt hj
  unfold base
  rw [Nat.add_assoc,hk _ hi]

def tiled (hL : 0<L) (X : Fin r → Coding.Cell I e → ZMod b) : Packs I b e r L :=
  fun i c j => X ⟨_,fits hL i j⟩ c

def untile (hL : 0<L) (Y : Packs I b e r L) (i : Fin r) (c : Coding.Cell I e) :=
  Y ⟨i.val/L,(place hL i).1⟩ c ⟨i.val%L,(place hL i).2⟩

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem tiled_ok (hL : 0<L) (X : Fin r → Coding.Cell I e → ZMod b) :
    untile hL (tiled hL X) = X := by
  funext i c
  apply congrArg (fun z => X z c)
  apply Fin.ext
  change i.val/L*L+i.val%L=i.val
  rw [Nat.mul_comm,Nat.div_add_mod]

variable {E : Type} [CommRing E] [Algebra (ZMod b) E]

def outcome (Q : Pairs I) (S : Finset (Address I)) (A : PowerVec (ZMod b) E e)
    (p : Bool) (X : Packs I b e r L) : Packs I b e r L :=
  fun i => Sweep.result Q S A p (X i)

theorem untile_outcome (Q : Pairs I) (S : Finset (Address I)) (A : PowerVec (ZMod b) E e)
    (p : Bool) (hL : 0<L) (X : Fin r → Coding.Cell I e → ZMod b) (i : Fin r) :
    untile hL (outcome Q S A p (tiled hL X)) i =
      Coding.selected (matrix Q A p) (Coding.strip e S) (X i) := by
  change Coding.selected (matrix Q A p) (Coding.strip e S) (untile hL (tiled hL X) i) = _
  rw [tiled_ok]

end Batch
end BSV2.Appendix.Gen.Emit.Grid
