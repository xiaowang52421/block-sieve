import BSV2.AppendixScaleFactorySliceResult

/-! Identify the executed forward and reverse maps with the existing
coding interface, independently in every group and every packed lane. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize)
open Gen.Emit.Grid.Clock.Mirror (weights)
variable {b B U l G F N t p e i n : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {d : Ports} {xs : List (Layer I E)} {P : Bank.Plan b} {L u z f R k : ℕ}
variable {T : ∀ i, Sync.Match (I i)} {a j D ell o g p₀ : ℕ}
variable {A : ∀ i, ℕ → Sync.Tick E (I i)} {M : Tensor.Family I E}
variable {A₀ q : ℕ} {α : ℝ}
namespace Slice

def lane (Y : Batch I b U k L) (i : Fin k) (j : Fin L) (x : Coding.Cell I U) := Y i x j

omit [∀ i, Fintype (I i)] in
theorem project_lane (S : Finset (Address I)) (Y : Batch I b U k L) (i : Fin k) (j : Fin L) :
    lane (project S Y) i j = Row.pick (Coding.strip U S) (lane Y i j) := by
  funext x
  simp only [lane,project,Row.pick,Coding.strip_mem]
  split <;> rfl

theorem forward (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E)
    (w : ∀ i, I i → ℤ) (J : Finset (Fin G)) (ell : ℕ) (rev : Bool)
    (Y : Batch I b U k L) (i : Fin k) (j : Fin L) :
    lane (result W M w J ell false rev Y) i j =
      Row.pick (Coding.strip U (hits w J ell))
        ((oriented rev (W.expandMatrix (Tensor.product M))).mulVec (lane Y i j)) :=
  project_lane (hits w J ell) (global W M rev Y) i j

theorem adjoint (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E)
    (w : ∀ i, I i → ℤ) (J : Finset (Fin G)) (ell : ℕ) (rev : Bool)
    (Y : Batch I b U k L) (i : Fin k) (j : Fin L) :
    lane (result W M w J ell true rev Y) i j =
      (oriented rev (W.expandMatrix (Tensor.product M))).transpose.mulVec
        (Row.pick (Coding.strip U (hits w J ell)) (lane Y i j)) := by
  rw [← project_lane]
  cases rev <;> rfl

theorem dual (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E)
    (w : ∀ i, I i → ℤ) (J : Finset (Fin G)) (ell : ℕ) (rev : Bool)
    (X Y : Batch I b U k L) (i : Fin k) (j : Fin L) :
    BSV2.pairing (lane (result W M w J ell true rev X) i j) (lane Y i j) =
      BSV2.pairing (lane X i j) (lane (result W M w J ell false rev Y) i j) := by
  rw [adjoint,forward,Row.transpose_pair,Row.pick_pair]

theorem atScan (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E)
    (w : ∀ i, I i → ℤ) (ell h : ℕ) (z : Fin (G/2^h)) (rev : Bool)
    (Y : Batch I b U k L) (i : Fin k) (j : Fin L) :
    lane (result W M w (chunk G (2^h) z.val) ell false rev Y) i j =
      Coding.selected (oriented rev (W.expandMatrix (Tensor.product M)))
        (Coding.atScan w ell h U z) (lane Y i j) :=
  funext fun x => result_rows W M w _ ell rev Y i x j

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

