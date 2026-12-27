import BSV2.ListedGridOrdinal

/-! One description serves both directions. The reverse network is constructed by traversing each gate backwards and scattering the output adjoints in ordinal order. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

open Grid Bank Coding
noncomputable section
variable {α : ℝ} [Fact (1<b)] [∀ i, DecidableEq (I i)]
  {K : Type} [CommRing K] [Algebra (ZMod b) K]
  {W : UniformShear b α} {B : PowerVec (ZMod b) K e}
  {C : Radix.Letters I} {T : ∀ i, ℕ → Sync.Tick K (I i)}
  {N f a : ℕ} {w : Mem}

open VDense

theorem Represents.oriented {X R : Type} [CommRing R] [Fintype X] {V : ℕ}
    {c : X ≃ Fin V × Fin e} {p : Net R (Fin V × Fin e) (Fin V × Fin e)}
    {M : Matrix X X R} (h : Represents c p M.mulVec) (rev : Bool) :
    Represents c (ordinalOrient rev p) (orient rev M).mulVec := by
  intro x i
  rw [run_ordinalOrient rev p _ h.matrix]
  have eq : orient rev (numberMatrix c M) = numberMatrix c (orient rev M) := by
    cases rev <;> rfl
  rw [eq]
  exact numberMatrix_run .. 

theorem Sequence.oriented (s : Sequence W B C T N f a w) (rev : Bool) :
    Represents (pairCode C e)
      (decode rev b e W.factor W.degree G (total I) N f a w)
      (orient rev (B.expandMatrix (product (chain (Sync.synchronize T N))))).mulVec :=
  s.represents.oriented rev

theorem Sequence.gates (s : Sequence W B C T N f a w) (rev : Bool)
    (ha : 0≤α) (u L : ℕ) (hl : 2≤L) (he : e ≤ 2^(7*L^3)) (hn : N≤L^u) :
    ((decode rev b e W.factor W.degree G (total I) N f a w).size : ℝ) ≤
      (total I : ℝ)*e*((G:ℝ)+1)^α*(L:ℝ)^(denseTickExponent u W.factor) := by
  have hq := (ticksSize_poly W ha u L e N hl he hn C (fun k j => T j k)).2
  refine le_trans ?_ hq
  apply Nat.cast_le.mpr
  exact (size_ordinalOrient rev _).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 s.forward_size) _)

end

end BSV2.RAM.Gen.ListedGrid
