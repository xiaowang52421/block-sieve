import BSV2.GenCodePoints

/-! Realize total inverse, unit tests and geometric evaluation points by the same bounded generator. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Seed
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
variable {n m : X → ℕ} {p d s u : ℕ} [hp : Fact p.Prime]

namespace Curve
open Polynomial Supply Lifting SparseCount
noncomputable section

theorem invertible_power (p d s : ℕ) [hp : Fact p.Prime] (z : Carrier p d s) (hz : IsUnit z) :
    z*z^(period p s*p^d-1)=1 := by
  have h := Nat.mul_pos ((Nat.zero_le s).trans_lt (fits p s)) (Nat.pow_pos (n:=d) hp.out.pos)
  rw [← pow_succ',Nat.sub_add_cancel h]
  exact (properties p d s).2.2.2 z hz

theorem Ready.units (h : Ready Γ n) (p d : ℕ) [hp : Fact p.Prime] : UnitOps (h.field p d) := by
  let : Fact (1 < p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt⟩
  refine ⟨fun x => (properties p d (n x)).1,?_⟩
  intro Y Δ f t z hz
  have ht := (h.scope t).order p
  have w := hz.pow ((ht.count.mul (.const (p^d))).sub (.const 1))
    ((ht.small.mul (.const (p^d))).mono fun _ => Nat.sub_le ..)
  classical
  apply (Elt.ite ((hz.mul w).test (.one _)) w (.zero _)).congr
  intro y
  split
  · rename_i h₁
    have hu : IsUnit (z y) := isUnit_iff_exists_inv.mpr ⟨_,h₁⟩
    exact hu.mul_left_cancel (h₁.trans (Ring.mul_inverse_cancel (z y) hu).symm)
  rename_i h₁
  exact (Ring.inverse_non_unit _ (fun hu => h₁ (invertible_power p d _ _ hu))).symm

theorem Ready.points (h : Ready Γ n) (p d : ℕ) [hp : Fact p.Prime]
    {j : ∀ x, Fin (n x)} (cj : Calc Γ (fun x => (j x).val)) :
    Elt (h.field p d) (fun x => point p d _ (j x)) := by
  let : Fact (1 < p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt⟩
  exact (Elt.gen (h.field p d)).pow cj (h.small.mono (fun x => (j x).isLt.le))

end
end Curve

end BSV2.RAM.Gen
