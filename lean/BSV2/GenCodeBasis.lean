import BSV2.GenCodeUnits

/-! Base coordinates in the computed extension and the factor-two overhead bound for the original accounting. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Seed
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
variable {n m : X → ℕ} {p d s u : ℕ} [hp : Fact p.Prime]

namespace Curve
open Polynomial Supply Lifting SparseCount
noncomputable section

def rank (p d s : ℕ) [Fact p.Prime] := (poly p d s).natDegree

def basis (p d s : ℕ) [Fact p.Prime] :
    PowerVec (ZMod (p^(d+1))) (Carrier p d s) (rank p d s) :=
  PowerVec.ofBasis (AdjoinRoot.powerBasis' (poly_ok p d s).1)

theorem rank_pos (p d s : ℕ) [Fact p.Prime] : 0 < rank p d s :=
  (poly_ok p d s).2.1

theorem rank_le (p d s : ℕ) [Fact p.Prime] : rank p d s ≤ 2*extDegree p s := by
  have h := extDegree_pos p s
  exact (poly_ok p d s).2.2.1.trans ((dim_le p s).trans (by omega))

theorem distinct (p d s : ℕ) [Fact p.Prime] : Coding.Separated (point p d s) :=
  (properties p d s).2.2.1

theorem Ready.rank_size (h : Ready Γ n) (p d : ℕ) [Fact p.Prime] :
    Ready Γ (fun x => rank p d (n x)) :=
  ⟨(h.field p d).degree,(h.field p d).small⟩

end
end Curve

end BSV2.RAM.Gen
