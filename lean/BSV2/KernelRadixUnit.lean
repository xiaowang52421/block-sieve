import BSV2.KernelRadixPaper
import BSV2.UnitStepListingFit

/-! The fixed-radix generator is a single finite-word program. It takes only the depth in register zero. Its output contains the count, four separate words per gate, and every ordered output reference. -/
namespace BSV2.Appendix.Gen.Emit.Radix
open RAM
variable {K : Type} [CommRing K] {p ν l r q : ℕ} {α : ℝ}

def UnitUniform (e : K ≃ Fin q) (l : ℕ) [NeZero l] (ζ : K) (α : ℝ) : Prop :=
  ∃ (C d W R : ℕ) (P : List Machine.Instr), Machine.UnitStep.Fixed W R P ∧
    ∀ k : ℕ, ∃ (G : DAG K (Fin k → Fin l) (Fin k → Fin l)) (m : Mem),
      G.Good (tensor l ζ k) ∧ (G.count:ℝ) ≤ (C:ℝ)*(l:ℝ)^k*((k:ℝ)+1)^α ∧
      4*G.count+l^k < wordSize (l^k) W ∧
      Machine.UnitStep.Output P W R (l^k) [k] (160*(l^k*(k+2)^d)) m ∧
      Listing e (tensorOrder l k) G m

theorem Uniform.unit [NeZero l] {e : K ≃ Fin q} {ζ : K} (hl : 2 ≤ l)
    (h : Uniform e l ζ (min α 1)) : UnitUniform e l ζ α := by
  obtain ⟨C,d,c,hc⟩ := h
  obtain ⟨W,R,hW,hf,hr⟩ := Machine.UnitStep.list_program c (3*d) (4*C+3) hl
  refine ⟨C,d,W,R,_,hf,fun k => ?_⟩
  obtain ⟨G,m,hG,hb,hm,he⟩ := hc k
  refine ⟨G,m,hG,?_,Machine.UnitStep.listing_fit hl (min_le_right ..) hW hb,hr k _ _ hm,he⟩
  exact hb.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by simp) (min_le_left ..)) (by positivity))

variable [Fact p.Prime] [Algebra (ZMod (p^(ν+1))) K]

theorem kernel_units (basis : Module.Basis (Fin r) (ZMod (p^(ν+1))) K)
    (hfield : IsField (K ⧸ Ideal.span {(p : K)})) (ζ : K) (hl : l=2 ∨ l=3)
    (hpl : p ≠ l) (hz : ζ^l=1)
    (hord : orderOf (Ideal.Quotient.mk (Ideal.span {(p : K)}) ζ)=l)
    (ha : 1/2 < α) :
    let : NeZero l := ⟨by omega⟩
    ∃ q : ℕ, ∃ e : K ≃ Fin q, UnitUniform e l ζ α := by
  let : NeZero l := ⟨by omega⟩
  obtain ⟨q,e,h⟩ := kernel basis hfield ζ hl hpl hz hord (lt_min ha (by norm_num : (1:ℝ)/2 < 1))
  exact ⟨q,e,h.unit (by omega)⟩

end BSV2.Appendix.Gen.Emit.Radix
