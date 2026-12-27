import BSV2.GenCodeBuild

/-! All coding points are consecutive powers of the generated unit. The period bound also supplies inversion over the lifted ring. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Seed
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
variable {n m : X → ℕ} {p d s u : ℕ} [hp : Fact p.Prime]

namespace Curve
open Polynomial Supply Lifting SparseCount
noncomputable section

abbrev Carrier (p d s : ℕ) [Fact p.Prime] := AdjoinRoot (poly p d s)

def point (p d s : ℕ) [Fact p.Prime] (j : Fin s) : Carrier p d s :=
  AdjoinRoot.root (poly p d s)^j.val

theorem properties (p d s : ℕ) [hp : Fact p.Prime] :
    Sync.Local (Carrier p d s) ∧ IsUnit (AdjoinRoot.root (poly p d s)) ∧
    Coding.Separated (point p d s) ∧ ∀ z : Carrier p d s, IsUnit z → z^(period p s*p^d)=1 := by
  obtain ⟨⟨hm,a,ha,he⟩,_⟩ := model p s
  obtain ⟨hF,_,_,hf⟩ := poly_ok p d s
  have h := hf.trans he
  let π := AdjoinRoot.lift _ _ (lifted_eval h)
  have hi : IsIntegral (ZMod p) a := Algebra.IsIntegral.isIntegral _
  have hu := @survives (p:=p) (d:=d) _ _ _ _ _ π (kernel hi hF h)
    (nilpotent p d _) hp.out.pos
  have hg : IsPrimitiveRoot (π (AdjoinRoot.root (poly p d s))) (period p s) := by
    unfold π
    rw [AdjoinRoot.lift_root]
    exact ha
  refine ⟨?_,hu (hg.ne_zero hm.ne'),?_,?_⟩
  · intro z
    by_cases hz : π z=0
    · exact Or.inr (hu (by rw [map_add,hz,map_one,add_zero];exact one_ne_zero))
    exact Or.inl (hu hz)
  · intro i j ne
    apply hu
    rw [point,point,map_sub,map_pow,map_pow,sub_ne_zero]
    exact fun e => ne (Fin.ext (hg.pow_inj (i.isLt.trans (fits p s)) (j.isLt.trans (fits p s)) e))
  intro z hz
  rw [pow_mul]
  apply unit_principal π (kernel hi hF h) (nilpotent p d _)
  let _ := Fintype.ofFinite (GaloisField p (dim p s))
  have hc := GaloisField.card p _ (dim_pos p s).ne'
  rw [Nat.card_eq_fintype_card] at hc
  rw [map_pow,period,← hc]
  exact FiniteField.pow_card_sub_one_eq_one _ (hz.map π).ne_zero

end
end Curve

end BSV2.RAM.Gen
