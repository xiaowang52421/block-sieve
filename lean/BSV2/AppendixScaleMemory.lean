import BSV2.AppendixScale

/-! A table entry consists of a source index and a separate contiguous
array of U unbatched coefficients. Inputs and outputs are row major. -/
namespace BSV2.Appendix.Product.Machine.Scale
open Finset RAM RAM.Expr RAM.Planes Tensor ShortCost
variable {b B L U l N n k a d p t u h r q w j i F G : ℕ}
  {m s v z : Mem} {P : Polynomial (ZMod b)}
variable {E X : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U} {T : Mono X E} {C : X ≃ Fin N}
  {A : X × Fin U → V b L}


structure Deck (W : PowerVec (ZMod b) E U) (C : X ≃ Fin N) (T : Mono X E)
    (m : Mem) (t p : ℕ) : Prop where
  source : ∀ i, m (t+(C i).val)=(C (T.perm.symm i)).val
  coeff : ∀ i, Raw m (p+(C i).val*U) (W.encode (T.scale i))

def Data (C : X ≃ Fin N) (m : Mem) (u : ℕ) (x : X × Fin U → V b L) :=
  ∀ i, Vector m (u+(C i).val*U) (row x i)

theorem row_end (p : ℕ) (C : X ≃ Fin N) (i : X) (U : ℕ) :
    p+(C i).val*U+U≤p+N*U := by
  have h := Nat.mul_le_mul_right U (show (C i).val+1≤N from (C i).isLt)
  rw [Nat.succ_mul] at h
  omega

theorem Deck.transfer (ht : Deck W C T m t p) (hv : Keeps h n m v)
    (hr : t+N≤h) (hp : p+N*U≤h) : Deck W C T v t p := by
  constructor
  · intro i
    rw [hv _ (Or.inl (by omega))]
    exact ht.source i
  intro i
  exact (ht.coeff i).transfer hv (Or.inl ((row_end _ _ _ _).trans hp))

theorem Data.transfer (hx : Data C m u A) (hv : Keeps h n m v)
    (hp : Apart u (N*U) h n) : Data C v u A := by
  intro i
  have := row_end u C i U
  exact (hx i).transfer hv (by unfold Apart at *;omega)

def arrange (C : X ≃ Fin N) (x : X × Fin U → V b L) (i : Fin (N*U)) :=
  x (C.symm i.divNat,i.modNat)

theorem Data.linear (hx : Data C m u A) : Vector m u (arrange C A) := by
  intro i
  let j : Fin N × Fin U := (i.divNat,i.modNat)
  let d := C.symm j.1
  have h := hx d j.2
  rw [show C d=j.1 from C.apply_symm_apply _,Nat.add_assoc] at h
  have he : j.1.val*U+j.2.val=i.val := by
    change i.val/U*U+i.val%U=i.val
    rw [Nat.mul_comm,Nat.div_add_mod]
  rw [he] at h
  exact h

theorem Data.unlinear (hx : Vector m u (arrange C A)) : Data C m u A := by
  intro i j
  have h := hx (finProdFinEquiv (C i,j))
  have he : arrange C A (finProdFinEquiv (C i,j))=A (i,j) := by
    change A (C.symm (finProdFinEquiv.symm (finProdFinEquiv (C i,j))).1,
      (finProdFinEquiv.symm (finProdFinEquiv (C i,j))).2)=_
    rw [Equiv.symm_apply_apply,C.symm_apply_apply]
  rw [he] at h
  change Rep _ (m (u+(j.val+U*(C i).val))) at h
  rw [Nat.mul_comm U,Nat.add_comm j.val,← Nat.add_assoc] at h
  exact h

structure Ready (b B L l U N a d t p u h : ℕ) : Prop where
  fit : Fit b L B l (2*U)
  inverse : a+U≤h
  front : d+U≤h
  source : t+N≤h
  scales : p+N*U≤h
  data : u+N*U≤h
  total : h+N*U+constSize U≤B

end BSV2.Appendix.Product.Machine.Scale
