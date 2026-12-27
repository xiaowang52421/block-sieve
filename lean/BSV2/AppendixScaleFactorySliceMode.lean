import BSV2.AppendixScaleFactorySlicePair

/-! Dense and coded calls have the same input frame. The physical
transpose flag is the exclusive-or of the two logical direction bits. -/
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

inductive Mode where
  | dense (complement : Bool)
  | scan

namespace Mode
variable (op : Mode)

def code (b l : ℕ) (driver : Bank.Driver) : Cmd :=
  match op with
  | .dense flip => (entire flip).run b l driver
  | .scan => pair b l driver

noncomputable def measured (P : Bank.Plan b) (A : ∀ i, ℕ → Sync.Tick E (I i))
    (w : ∀ i, I i → ℤ) (a F U n k D j ell : ℕ) :=
  match op with
  | .dense flip => (entire flip).exactTime P A w a F U n k D j ell
  | .scan => pairTime P A w a F U n k D j ell

noncomputable def apply (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E)
    (w : ∀ i, I i → ℤ) (J : Finset (Fin G)) (ell : ℕ) (adj rev : Bool)
    (Y : Batch I b U k L) :=
  match op with
  | .dense flip => across W M ((entire flip).axes J) (direction adj rev) Y
  | .scan => result W M w J ell adj rev Y

theorem code_ok [Fact (1<b)] [NeZero L] (s : Mem) (neg adj rev : Bool)
    (h : Bounds P B L l a G F (total I) U n k R D j ell)
    (hx : Resident P W C T A (board a G F (total I) U (2*n) k) F n m)
    (hm : ∀ i, Sync.run (A i) n=(M i).mulVec)
    (Y : Batch I b U k L) (hy : Transit.WholeData C m (buf a G F (total I) U n k R) Y) :
    let w := board a G F (total I) U (2*n) k
    let p' := buf a G F (total I) U n k R
    let frame₀ := start (push s adj.toNat) P a L G F (total I) U n k R D j ell neg (direction adj rev)
    ∃ v, Cmd.Runs m frame₀ B (op.measured P A (weights T neg) a F U n k D j ell)
        v (op.code b l P.driver) ∧
      Untouched w.mirror (p'+k*(U*total I)) m v ∧
      Resident P W C T A w F n v ∧
      Transit.WholeData C v p' (op.apply W M (weights T neg) (chunk G D j) ell adj rev Y) := by
  cases op with
  | dense flip =>
    obtain ⟨v,hv,hk,hr,hout⟩ := (entire flip).exact_run (push s adj.toNat) neg
      (direction adj rev) h hx hm Y hy
    rw [entire_action] at hout
    exact ⟨v,hv,hk,hr,hout⟩
  | scan => exact pair_ok s neg adj rev h hx hm Y hy

theorem all_result (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E)
    (w : ∀ i, I i → ℤ) (ell : ℕ) (adj rev : Bool) (Y : Batch I b U k L) :
    (dense false).apply W M w (chunk G G 0) ell adj rev Y=global W M (direction adj rev) Y := by
  rw [← entire_global W M w ell,entire_action]
  rfl

theorem empty_result (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E)
    (w : ∀ i, I i → ℤ) (ell : ℕ) (adj rev : Bool) (Y : Batch I b U k L) :
    (dense true).apply W M w (chunk G G 0) ell adj rev Y=Y := by
  have he : partialOp M ∅=1 := by
    unfold partialOp
    rw [← product_one]
    congr 1
  simp only [apply,axes_empty]
  funext i x j
  simp only [across,evaluate,he,W.expand_one,oriented,Matrix.transpose_one,ite_self,Matrix.one_mulVec]

end Mode

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

