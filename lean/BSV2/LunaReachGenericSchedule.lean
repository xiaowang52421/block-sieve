import BSV2.LunaReachGenericPair

/-! Every piece occupies one tick, and the tail is idle. No common
period or bound on the individual alphabets is required. -/
namespace BSV2.Sync
open Tensor SparseCount Finset
variable {G : ℕ} {I : Fin G → Type} {E : Type} [CommRing E]
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

noncomputable def pieceTick : Piece I E → ∀ i, Tick E (I i)
  | .mono T, i => ⟨(T i).perm.symm,(T i).scale,Match.idle _⟩
  | .shear P, i => ⟨Equiv.refl _,fun _ => 1,Match.fromPair (P i)⟩

theorem pieceTick_act (p : Piece I E) (i : Fin G) :
    (pieceTick p i).act = (factors p i).mulVec := by
  cases p with
  | mono T =>
    funext x y
    change (Match.idle (I i)).act (fun y => (T i).scale y * x ((T i).perm.symm y)) y = _
    rw [Match.idle_act]
    exact (Mono.evaluate (T i) x y).symm
  | shear P =>
    funext x
    change (Match.fromPair (P i)).act (fun y => 1*x y) = _
    simp only [one_mul]
    exact Match.fromPair_act _ _

noncomputable def pieceSchedule : List (Piece I E) → ∀ i, ℕ → Tick E (I i)
  | [], i, _ => Tick.idle E (I i)
  | p::_, i, 0 => pieceTick p i
  | _::ps, i, k+1 => pieceSchedule ps i k

private theorem run_shift {X : Type} (p : ℕ → Tick E X) (n : ℕ) :
    run p (n+1) = run (fun k => p (k+1)) n ∘ (p 0).act := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,ih,run]
    rfl

theorem pieceSchedule_run (ps : List (Piece I E)) (i : Fin G) :
    run (pieceSchedule ps i) ps.length = (chain ps i).mulVec := by
  induction ps with
  | nil =>
    funext x
    simp [run,chain]
  | cons p ps ih =>
    rw [List.length_cons,run_shift]
    change run (pieceSchedule ps i) ps.length ∘ (pieceTick p i).act = _
    rw [ih,pieceTick_act]
    funext x
    exact Matrix.mulVec_mulVec x _ _

theorem pieceSchedule_product (ps : List (Piece I E)) (x y : Address I) :
    product (chain ps) y x =
      ∏ i, run (pieceSchedule ps i) ps.length (Pi.single (x i) 1) (y i) := by
  rw [product_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [pieceSchedule_run]
  simp [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]

theorem pieceSchedule_bound (ps : List (Piece I E)) :
    ∃ (d : ℕ) (p : ∀ i, ℕ → Tick E (I i)), d ≤ ps.length ∧
      ∀ i, run (p i) d = (chain ps i).mulVec :=
  ⟨ps.length,pieceSchedule ps,le_rfl,pieceSchedule_run ps⟩

end BSV2.Sync

