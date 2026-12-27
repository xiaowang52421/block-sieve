import BSV2.AppendixDrive

/-!
The checks and two return spectra are the only rows passing through full
Fourier transforms. Algebraic correctness is independent of their cost.
-/
namespace BSV2.Appendix
open Matrix Finset
variable {E J D X : Type} [CommRing E] {l M t : ℕ} {F : Phase E l}
  [Fintype X] [DecidableEq X] [Fintype J] [Fintype D]

def forwardChecks (P : Spectrum F X M) (H : Matrix D J E) (x : J × X → E) :=
  along P.S (mix (fun _ => H) x)

def restoreRows (P : Spectrum F X M) (H : Matrix D J E) (a : D × X → E) :=
  mix (fun _ => H.transpose) (along P.U a)

def spectralResponse (P : Spectrum F X M) (H : Matrix D J E)
    (R : Plane l M → Matrix D D E) (y x : J × X → E) :=
  mix (R ∘ P.key)
    (forwardChecks P H y - perCell (phaseProduct F ∘ P.key) (forwardChecks P H x))

omit [Fintype D] in
theorem forwardChecks_spec (P : Spectrum F X M) (H : Matrix D J E) (x : J × X → E) (i : X) :
    column (forwardChecks P H x) i = H.mulVec (column (along P.S x) i) :=
  along_mix .. 

omit [Fintype J] in
theorem restoreRows_spec (P : Spectrum F X M) (H : Matrix D J E) (a : D × X → E) (i : X) :
    column (along P.S (restoreRows P H a)) i = H.transpose.mulVec (column a i) := by
  rw [restoreRows,along_mix,along_mul,P.right,along_one]

theorem spectralResponse_spec (P : Spectrum F X M) (H : Matrix D J E)
    (R : Plane l M → Matrix D D E) (y x : J × X → E) (i : X) :
    column (spectralResponse P H R y x) i = (R (P.key i)).mulVec
      (H.mulVec (column (along P.S y) i) - phaseProduct F (P.key i) •
        H.mulVec (column (along P.S x) i)) := by
  rw [spectralResponse,column_mix,column_sub,column_perCell,forwardChecks_spec,
      forwardChecks_spec,Function.comp_apply,Function.comp_apply]

variable [NeZero l] [DecidableEq J]

def combineResult (P : Spectrum F X M) (A : Input l M → Matrix J J E)
    (H : Matrix D J E) (t : ℕ) (y : J × X → E) (a : D × X → E) :=
  y - (drive P.op A)^[t] (restoreRows P H a) +
    restoreRows P H (perCell (phaseProduct F ∘ P.key) a)

theorem restore_identity (P : Spectrum F X M) {A : Input l M → Matrix J J E}
    {H : Matrix D J E} {R : Plane l M → Matrix D D E} (hlaw : RepairLaw F A H R t)
    (x : J × X → E) :
    let y := (drive P.op A)^[t] x
    combineResult P A H t y (spectralResponse P H R y x) = along P.goal x := by
  dsimp only
  apply along_inj P.S_inj
  have hcol : ∀ y z : J × X → E, (∀ i, column y i = column z i) → y = z :=
    fun _ _ h => funext fun ⟨j,i⟩ => congrFun (h i) j
  apply hcol
  intro i
  simp only [combineResult,along_add,along_sub,column_add,column_sub,iterate_spec,
      restoreRows_spec,column_perCell,spectralResponse_spec,goal_spec,Function.comp_apply]
  exact hlaw (P.key i) (column (along P.S x) i)

end BSV2.Appendix
