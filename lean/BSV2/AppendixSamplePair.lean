import BSV2.AppendixBankRun

/-!
An executable small-ring test instance. The product of eight
binary Fourier blocks on a four-letter alphabet equals U ⊗ U over
the field of three elements. The identity is kernel-checked entrywise.
-/
namespace BSV2.Appendix.Gen.Sample
open Kernel Matrix Finset Tensor
abbrev R := ZMod 3
def F : Phase R 2 := twoPhase 2 (by decide)
def perm (i j : Fin 4) : Fin 4 ≃ Option (Option (Fin 2)) :=
  let r := Equiv.swap i 0
  ((r.trans (Equiv.swap (r j) 1)).trans (finSuccEquiv' (3 : Fin 4))).trans
    (finSuccEquiv' (2 : Fin 3)).optionCongr
def G (i j : Fin 4) :=
  (padded (padded F.forwardMatrix)).submatrix (perm i j) (perm i j)
def factor (i j : Fin 4) : Recipe F (G i j) :=
  .relabel (.pad (.pad .focal)) (perm i j) (perm i j)
def M := ((G 3 0 * G 3 2) * (G 0 2 * G 0 1)) * ((G 0 3 * G 1 3) * (G 1 0 * G 0 1))
def factors : Recipe F M :=
  .mul (.mul (.mul (factor 3 0) (factor 3 2)) (.mul (factor 0 2) (factor 0 1)))
    (.mul (.mul (factor 0 3) (factor 1 3)) (.mul (factor 1 0) (factor 0 1)))
def code : Twin ≃ Fin 4 := finProdFinEquiv

theorem factor_eq : M.submatrix code code = cartesian (U R) (U R) := by
  have he : ∀ i j : Fin 4, M i j = cartesian (U R) (U R) (code.symm i) (code.symm j) := by
    intro i j;fin_cases i <;> fin_cases j <;> decide +kernel
  ext i j
  rw [Matrix.submatrix_apply]
  simpa only [Equiv.symm_apply_apply] using he (code i) (code j)
def paired : Paired F := Eq.ndrec (motive:=fun Z => Recipe F Z) (factors.relabel code code) factor_eq


end BSV2.Appendix.Gen.Sample
