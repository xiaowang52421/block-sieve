import BSV2.GenCodeBasis
import BSV2.RAMVanderPlan

/-! Compute the triangular exponent and both signed powers of the unit in the generated extension. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Seed
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
variable {n m : X → ℕ} {p d s u : ℕ} [hp : Fact p.Prime]
namespace Curve
open Hankel Coding.Chirp
noncomputable section

abbrev rootAt (p d s : ℕ) [Fact p.Prime] := AdjoinRoot.root (poly p d s)

theorem triangular (h : Ready Γ m) : Ready Γ (fun x => tri (m x)) :=
  ⟨(h.count.mul (h.count.add (.const 1))).quot (.const 2) (fun _ => by decide),
   (h.small.mul (h.small.add (.const 1))).mono fun _ => Nat.div_le_self ..⟩

variable (p d : ℕ) [Fact p.Prime]

theorem Ready.falling (h : Ready Γ n) (v : Ready Γ m) :
    Elt (h.field p d) (fun x => down (rootAt p d (n x)) (m x)) := by
  let : Fact (1<p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt⟩
  exact ((Elt.gen (h.field p d)).inverse (h.units p d)).pow
    (triangular v).count (triangular v).small

theorem Ready.rising (h : Ready Γ n) (v : Ready Γ m) :
    Elt (h.field p d) (fun x => rootAt p d (n x) ^ tri (m x)) := by
  let : Fact (1<p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt⟩
  exact (Elt.gen (h.field p d)).pow (triangular v).count (triangular v).small

end
end Curve

end BSV2.RAM.Gen
