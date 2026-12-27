import BSV2.Matching

/-! Simultaneous layers on a dependent grid, preserving the user-specified
tensor product rather than a Cartesian product of independent transforms. -/
namespace BSV2.Sync
open Tensor Finset Matrix
variable {G d : ℕ} {E X : Type} [CommRing E] {I : Fin G → Type}

def Tick.asMono (A : Tick E X) : Mono X E :=
  ⟨A.src.symm,A.scale⟩

theorem Tick.asMono_correct [Fintype X] [DecidableEq X] (A : Tick E X) :
    A.asMono.op.mulVec = A.first := by
  funext x i
  rw [Mono.evaluate];rfl

variable [∀ i,Fintype (I i)] [∀ i,DecidableEq (I i)]

noncomputable def synchronize (P : ∀ i, ℕ → Tick E (I i)) : ℕ → List (Piece I E)
  | 0 => []
  | d+1 => synchronize P d ++ [.mono (fun i => (P i d).asMono), .shear (fun i => (P i d).combine.paired)]

omit [CommRing E] in
theorem synchronize_len (P : ∀ i, ℕ → Tick E (I i)) (d : ℕ) :
    (synchronize P d).length = 2*d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [synchronize,List.length_append,List.length_cons,List.length_nil,ih];omega

theorem chain_append (ps qs : List (Piece I E)) (i : Fin G) :
    chain (ps++qs) i = chain qs i * chain ps i := by
  induction ps with
  | nil => rw [List.nil_append,chain,mul_one]
  | cons t ts ih => simp only [List.cons_append,chain,ih,mul_assoc]

theorem synchronized_action (P : ∀ i, ℕ → Tick E (I i)) (d : ℕ) (i : Fin G) :
    (chain (synchronize P d) i).mulVec = run (P i) d := by
  induction d with
  | zero => funext x; rw [synchronize,chain,Matrix.one_mulVec];rfl
  | succ d ih =>
    funext x
    rw [synchronize,chain_append,← Matrix.mulVec_mulVec,ih,run,Function.comp_apply]
    simp only [chain,one_mul,← Matrix.mulVec_mulVec]
    change (pairOp (P i d).combine.paired).mulVec
      ((P i d).asMono.op.mulVec _) = _
    rw [Tick.asMono_correct,Match.matrix_eq]
    rfl

theorem synchronize_matrices (M : Family I E) (h : ∀ i, Depth d (M i).mulVec) :
    ∃ ps : List (Piece I E), ps.length = 2*d ∧ chain ps = M := by
  choose P hP using h
  refine ⟨synchronize P d,synchronize_len _ _,?_⟩
  funext i
  exact Matrix.mulVec_injective ((synchronized_action P d i).trans (hP i))

end BSV2.Sync

