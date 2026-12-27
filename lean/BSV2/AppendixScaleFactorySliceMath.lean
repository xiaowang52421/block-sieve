import BSV2.AppendixScaleFactorySliceBoard

/-! A selected tensor product commutes with its row projection. This
remains true after expanding the extension and transposing over ZMod. -/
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

abbrev Batch (I : Fin G → Type) (b U k L : ℕ) := Fin k → Address I × Fin U → V b L

def project (S : Finset (Address I)) (Y : Batch I b U k L) : Batch I b U k L :=
  fun i x => if x.1∈S then Y i x else 0

def across (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E) (J : Finset (Fin G))
    (rev : Bool) (Y : Batch I b U k L) : Batch I b U k L :=
  fun i => evaluate (oriented rev (W.expandMatrix (partialOp M J))) (Y i)

def global (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E)
    (rev : Bool) (Y : Batch I b U k L) : Batch I b U k L :=
  fun i => evaluate (oriented rev (W.expandMatrix (Tensor.product M))) (Y i)

omit [∀ i, Fintype (I i)] in
theorem same_side (h : Whole J S) (rev : Bool) (x y : Address I × Fin U)
    (hx : oriented rev (W.expandMatrix (partialOp M J)) x y ≠ 0) :
    x.1∈S ↔ y.1∈S := by
  cases rev with
  | false =>
    have hn : partialOp M J x.1 y.1≠0 := fun hz => hx (W.expand_zero x y hz)
    exact h _ _ (Tensor.fixed hn)
  | true =>
    have hn : partialOp M J y.1 x.1≠0 := fun hz => hx (W.expand_zero y x hz)
    exact (h _ _ (Tensor.fixed hn)).symm

theorem project_across (h : Whole J S) (rev : Bool) (Y : Batch I b U k L) :
    project S (across W M J rev Y) = across W M J rev (project S Y) := by
  let P := oriented rev (W.expandMatrix (partialOp M J))
  funext i x j
  by_cases hx : x.1∈S
  · simp only [project,ite_eq_left hx,across,evaluate,Matrix.mulVec,dotProduct]
    apply sum_congr rfl
    intro y _
    by_cases he : P x y=0
    · exact (congrArg (fun z => z*Y i y j) he).trans ((zero_mul _).trans
        (by change 0=P x y*_;rw [he,zero_mul]))
    · rw [ite_eq_left ((same_side (W:=W) (M:=M) h rev x y he).mp hx)]
  · simp only [project,ite_eq_right hx,Pi.zero_apply,across,evaluate,Matrix.mulVec,dotProduct]
    symm
    apply sum_eq_zero
    intro y _
    by_cases he : P x y=0
    · change P x y*_=0
      rw [he,zero_mul]
    · have hy : y.1∉S := fun h' => hx ((same_side (W:=W) (M:=M) h rev x y he).mpr h')
      rw [ite_eq_right hy,Pi.zero_apply,mul_zero]

theorem split (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E) (J : Finset (Fin G))
    (rev : Bool) (Y : Batch I b U k L) :
    across W M Jᶜ rev (across W M J rev Y)=global W M rev Y := by
  funext i
  unfold across global
  rw [evaluate_mul]
  cases rev
  · simp only [oriented,Bool.false_eq_true,ite_false,← W.expand_mul,← product_split]
  · simp only [oriented,ite_true,← Matrix.transpose_mul,← W.expand_mul,← product_flip]

theorem split_reverse (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E) (J : Finset (Fin G))
    (rev : Bool) (Y : Batch I b U k L) :
    across W M J rev (across W M Jᶜ rev Y)=global W M rev Y := by
  simpa only [compl_compl] using split W M Jᶜ rev Y

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

