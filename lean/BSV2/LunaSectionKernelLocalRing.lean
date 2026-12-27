import BSV2.LunaSectionKernelLocalPhase
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! The local data of a finite algebra over a prime-power residue ring. -/
namespace BSV2.Appendix.LocalData
variable {K : Type} [CommRing K] {p ν : ℕ} [Fact p.Prime]
variable [Algebra (ZMod (p^(ν+1))) K]

noncomputable def ofAlgebra [Module.Finite (ZMod (p^(ν+1))) K]
    (hfield : IsField (K ⧸ Ideal.span {(p : K)})) : LocalData K p ν := by
  classical
  letI : NeZero (p^(ν+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let I : Ideal K := Ideal.span {(p : K)}
  letI : I.IsMaximal := Ideal.Quotient.maximal_of_isField I hfield
  letI : Field (K ⧸ I) := Ideal.Quotient.field I
  letI : Finite K := Module.finite_of_finite (ZMod (p^(ν+1)))
  letI : Finite (K ⧸ I) := Finite.of_surjective _ (Ideal.Quotient.mk_surjective)
  have hp0 : (p : K ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  letI : CharP (K ⧸ I) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp0
  exact {
    residue := K ⧸ I
    field := inferInstance
    finite := inferInstance
    char := inferInstance
    reduce := Ideal.Quotient.mk I
    kernel := by
      intro x hx
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    nilpotent := by
      have h0 : ((p^(ν+1) : ℕ) : ZMod (p^(ν+1))) = 0 := ZMod.natCast_self _
      have h1 := congrArg (algebraMap (ZMod (p^(ν+1))) K) h0
      simpa only [map_natCast, map_zero, Nat.cast_pow, map_pow] using h1
  }

noncomputable def ofBasis {r : ℕ}
    (basis : Module.Basis (Fin r) (ZMod (p^(ν+1))) K)
    (hfield : IsField (K ⧸ Ideal.span {(p : K)})) : LocalData K p ν := by
  letI : Module.Finite (ZMod (p^(ν+1))) K := Module.Finite.of_basis basis
  exact ofAlgebra hfield

end BSV2.Appendix.LocalData