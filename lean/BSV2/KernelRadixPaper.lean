import BSV2.KernelRadixEmit
import BSV2.LunaSectionKernelLocalBridge

/-! The fixed-radix proposition for every finite free algebra of the stated kind.
An arbitrary fixed numbering of the scalars is allowed. Its tables enter the fixed program. -/
namespace BSV2.Appendix.Gen.Emit.Radix

variable {K : Type} [CommRing K] {p ν l r q : ℕ} [Fact p.Prime]
  [Algebra (ZMod (p^(ν+1))) K] {α : ℝ}

theorem kernel_encoded (basis : Module.Basis (Fin r) (ZMod (p^(ν+1))) K)
    (hfield : IsField (K ⧸ Ideal.span {(p : K)})) (ζ : K) (hl : l=2 ∨ l=3)
    (hpl : p ≠ l) (hz : ζ^l=1)
    (hord : orderOf (Ideal.Quotient.mk (Ideal.span {(p : K)}) ζ)=l)
    (ha : 1/2 < α) (e : K ≃ Fin q) :
    let : NeZero l := ⟨by omega⟩
    Uniform e l ζ α := by
  classical
  let : Fintype K := Fintype.ofEquiv (Fin q) e.symm
  have hp := (Fact.out : p.Prime)
  have hl' : l.Prime := by rcases hl with rfl|rfl <;> decide
  have : Fact l.Prime := ⟨hl'⟩
  have hc := (Nat.coprime_primes hp hl').mpr hpl
  exact uniform_of_local e (LocalData.phaseOfBasis basis hfield ζ hl' hpl hz hord)
    (LocalData.ofBasis basis hfield) hl hc ha

theorem kernel (basis : Module.Basis (Fin r) (ZMod (p^(ν+1))) K)
    (hfield : IsField (K ⧸ Ideal.span {(p : K)})) (ζ : K) (hl : l=2 ∨ l=3)
    (hpl : p ≠ l) (hz : ζ^l=1)
    (hord : orderOf (Ideal.Quotient.mk (Ideal.span {(p : K)}) ζ)=l)
    (ha : 1/2 < α) :
    let : NeZero l := ⟨by omega⟩
    ∃ q : ℕ, ∃ e : K ≃ Fin q, Uniform e l ζ α := by
  classical
  let : NeZero (p^(ν+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let : Module.Finite (ZMod (p^(ν+1))) K := Module.Finite.of_basis basis
  have : Finite K := Module.finite_of_finite (ZMod (p^(ν+1)))
  let : Fintype K := Fintype.ofFinite K
  exact ⟨_,Fintype.equivFin K,kernel_encoded basis hfield ζ hl hpl hz hord ha _⟩

end BSV2.Appendix.Gen.Emit.Radix
