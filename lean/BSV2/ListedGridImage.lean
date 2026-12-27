import BSV2.ListedGridSlice

/-! A five-word header gives the dimensions and the number of following gates or table records. Only the two compilation constants and the base modulus are fixed in advance. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

open Grid Bank Coding VDense
noncomputable section
variable {α : ℝ} [Fact (1<b)] [∀ i, DecidableEq (I i)]
  {K : Type} [CommRing K] [Algebra (ZMod b) K]
  {W : UniformShear b α} {B : PowerVec (ZMod b) K e}
  {C : Radix.Letters I} {ps : List (Piece I K)} {q : Finset (Fin G)}
  {d start N f a : ℕ} {sel : Fin d ≃ ↥q} {w : Mem}

def imageLength (factor degree : ℕ) (m : Mem) :=
  let r := denseK (m 0) (m 2)
  5 + ((Bank.size factor r + steps factor r degree) +
    m 4 * tickWords (m 0) (m 1) (m 2) (m 3))

def readImage (rev : Bool) (b factor degree : ℕ) (m : Mem) :=
  decode rev b (m 3) factor degree (m 0) (m 2) (m 4) (m 1) 0 (Flat.atBase 5 m)

def readAs (rev : Bool) (b factor degree : ℕ) (m : Mem)
    {V e : ℕ} (hV : m 2=V) (he : m 3=e) :
    Net (ZMod b) (Fin V × Fin e) (Fin V × Fin e) := by
  subst V e
  exact readImage rev b factor degree m

theorem readAs_eq (rev : Bool) (b factor degree : ℕ) (m : Mem)
    {V e : ℕ} (hV : m 2=V) (he : m 3=e) :
    readAs rev b factor degree m hV he =
      decode rev b e factor degree (m 0) V (m 4) (m 1) 0 (Flat.atBase 5 m) := by
  subst V e
  rfl

def ImageCorrect (W : UniformShear b α) (B : PowerVec (ZMod b) K e) (C : Radix.Letters I)
    (ps : List (Piece I K)) (sel : Fin d ≃ ↥q) (start N u L len : ℕ) (m : Mem) :=
  imageLength W.factor W.degree m = len ∧
  ∃ (hV : m 2 = volume I sel) (he : m 3=e), ∀ rev : Bool,
    let P := readAs rev b W.factor W.degree m hV he
    (∀ (v : Selected I q × Fin e → ZMod b) (x : Selected I q × Fin e),
      P.run (v ∘ (inputCode C sel e).symm) (inputCode C sel e x) =
        (sliceMatrix B ps q start N rev).mulVec v x) ∧
    (P.size : ℝ) ≤ (volume I sel : ℝ)*e*((d:ℝ)+1)^α*(L:ℝ)^(denseTickExponent u W.factor)

def Output (W : UniformShear b α) (B : PowerVec (ZMod b) K e) (C : Radix.Letters I)
    (ps : List (Piece I K)) (sel : Fin d ≃ ↥q) (start N u L t len : ℕ) (w : Mem) :=
  ∀ m : Mem, (∀ i<len, m i=w (t+i)) → ImageCorrect W B C ps sel start N u L len m

end

end BSV2.RAM.Gen.ListedGrid
