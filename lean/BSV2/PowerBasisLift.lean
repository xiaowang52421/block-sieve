import BSV2.SeedDesign
import Mathlib.RingTheory.Nilpotent.Basic

/-! A lift of the residue generator is a power basis whenever it has the
same image as the original generator modulo a nilpotent rational prime.
The proof inverts the basis change by nilpotence of its error. -/
namespace BSV2.Lifting
variable {R E K : Type} [CommRing R] [CommRing E] [Algebra R E] [CommRing K]
  {p d : ℕ}

private theorem error_nilpotent (hnil : (p:E)^(d+1) = 0)
    (D : Module.End R E) (hd : ∀ x, (p:E) ∣ D x) : IsNilpotent D := by
  have h : ∀ k : ℕ, ∀ x, (p:E)^k ∣ (D^k) x := by
    intro k x
    induction k with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ k ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨v,hv⟩ := hd u
      refine ⟨v,?_⟩
      rw [pow_succ' D, mul_apply_eq_comp,hu,← Nat.cast_pow,← nsmul_eq_mul,
        map_nsmul,nsmul_eq_mul,Nat.cast_pow,hv,pow_succ,mul_assoc]
  refine ⟨d+1,LinearMap.ext fun x => ?_⟩
  have hx := h (d+1) x
  rw [hnil,zero_dvd_iff] at hx
  exact hx

theorem power_basis_lift (π : E →+* K) (hk : ∀ x, π x = 0 → (p:E) ∣ x)
    (hnil : (p:E)^(d+1) = 0) (B : PowerBasis R E) {y : E} (hy : π y = π B.gen) :
    ∃ A : PowerBasis R E, A.gen = y ∧ A.dim = B.dim := by
  let f : Module.End R E := B.basis.constr R (fun i => y^i.val)
  have hf (i : Fin B.dim) : f (B.basis i) = y^i.val :=
    B.basis.constr_basis R (fun i => y^i.val) i
  have he (x : E) : π (f x) = π x := by
    rw [← B.basis.sum_repr x,map_sum,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,hf,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,map_pow,hy,
      B.basis_eq_pow,map_pow]
  have hn : IsNilpotent (1-f) := by
    refine error_nilpotent hnil _ fun x => hk _ ?_
    change π (x-f x) = 0
    rw [map_sub,he,sub_self]
  have hu := hn.isUnit_one_sub
  rw [sub_sub_cancel] at hu
  let e := LinearEquiv.ofBijective f ((Module.End.isUnit_iff f).mp hu)
  refine ⟨⟨y,B.dim,B.basis.map e,?_⟩,rfl,rfl⟩
  intro i
  rw [Module.Basis.map_apply]
  exact hf i

end BSV2.Lifting
