import BSV2.AppendixScaleFactorySliceMath

/-! For a base-ring transpose of a chosen segment, rev transposes the
full product. Independently, adj transposes the complete selected-row map. -/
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

def direction (adj rev : Bool) := if adj then !rev else rev
def first (adj : Bool) : Slice := if adj then restricted else entire false
def last (adj : Bool) : Slice := if adj then entire false else restricted

noncomputable def result (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E)
    (w : ∀ i, I i → ℤ) (J : Finset (Fin G)) (ell : ℕ) (adj rev : Bool)
    (Y : Batch I b U k L) :=
  if adj then global W M (!rev) (project (hits w J ell) Y)
  else project (hits w J ell) (global W M rev Y)

theorem entire_action (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E)
    (w : ∀ i, I i → ℤ) (J : Finset (Fin G)) (ell : ℕ) (flip rev : Bool)
    (Y : Batch I b U k L) :
    (entire flip).action W M w J ell rev Y=across W M ((entire flip).axes J) rev Y := by
  funext i x
  simp only [action,value,sites,mem_univ,ite_true,across]

theorem entire_global (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E)
    (w : ∀ i, I i → ℤ) (ell : ℕ) (rev : Bool) (Y : Batch I b U k L) :
    (entire false).action W M w (chunk G G 0) ell rev Y=global W M rev Y := by
  rw [entire_action,axes_all]
  unfold across global
  rw [Tensor.all]

theorem compose (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E)
    (w : ∀ i, I i → ℤ) (J : Finset (Fin G)) (ell : ℕ) (adj rev : Bool)
    (Y : Batch I b U k L) :
    (last adj).action W M w J ell (direction adj rev)
        ((first adj).action W M w J ell (direction adj rev) Y)=result W M w J ell adj rev Y := by
  cases adj
  · change project (hits w J ell) (across W M Jᶜ rev
      ((entire false).action W M w J ell rev Y))=project _ _
    rw [entire_action]
    exact congrArg (project (hits w J ell)) (split W M J rev Y)
  · change (entire false).action W M w J ell (!rev)
      (project (hits w J ell) (across W M Jᶜ (!rev) Y))=global W M (!rev) _
    rw [entire_action,project_across (whole_hits w J ell)]
    exact split_reverse W M J (!rev) _

theorem result_rows (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E)
    (w : ∀ i, I i → ℤ) (J : Finset (Fin G)) (ell : ℕ) (rev : Bool)
    (Y : Batch I b U k L) (i : Fin k) (x : Coding.Cell I U) (j : Fin L) :
    result W M w J ell false rev Y i x j =
      Coding.selected (oriented rev (W.expandMatrix (Tensor.product M)))
        (Coding.strip U (hits w J ell)) (fun z => Y i z j) x := by
  simp only [result,Bool.false_eq_true,ite_false,project,global,
    Coding.selected,Coding.strip_mem]
  split <;> rfl

theorem result_padded (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E)
    (w : ∀ i, I i → ℤ) (J : Finset (Fin G)) (ell : ℕ) (rev : Bool)
    (Y : Batch I b U k L) (hy : ∀ i x, x.1∉hits w J ell → Y i x=0) :
    result W M w J ell true rev Y=global W M (!rev) Y := by
  have hp : project (hits w J ell) Y=Y := by
    funext i x
    by_cases hx : x.1∈hits w J ell
    · exact ite_eq_left hx
    · exact (ite_eq_right hx).trans (hy i x hx).symm
  simp only [result,ite_true,hp]

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

