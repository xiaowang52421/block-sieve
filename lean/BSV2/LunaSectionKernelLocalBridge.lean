import BSV2.LunaSectionKernelLocalRing

/-! Direct bridge from a chosen finite basis and a residue primitive root to a phase. -/
namespace BSV2.Appendix.LocalData
variable {K : Type} [CommRing K] {p ν l r : ℕ} [Fact p.Prime]
variable [Algebra (ZMod (p^(ν+1))) K]
variable (basis : Module.Basis (Fin r) (ZMod (p^(ν+1))) K)
variable (hfield : IsField (K ⧸ Ideal.span {(p : K)}))

theorem ofBasis_reduce (x : K) :
    (ofBasis basis hfield).reduce x = Ideal.Quotient.mk (Ideal.span {(p : K)}) x := rfl

noncomputable def phaseOfBasis (ζ : K) (hl : l.Prime) (hpl : p ≠ l)
    (hz : ζ ^ l = 1)
    (hord : orderOf (Ideal.Quotient.mk (Ideal.span {(p : K)}) ζ) = l) : Phase K l :=
  (ofBasis basis hfield).phase ζ hl hpl hz hord

@[simp] theorem phaseOfBasis_root (ζ : K) (hl : l.Prime) (hpl : p ≠ l)
    (hz : ζ ^ l = 1)
    (hord : orderOf (Ideal.Quotient.mk (Ideal.span {(p : K)}) ζ) = l) :
    (phaseOfBasis basis hfield ζ hl hpl hz hord).root = ζ := rfl

end BSV2.Appendix.LocalData