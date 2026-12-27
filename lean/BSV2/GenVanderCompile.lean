import BSV2.GenVanderTable

/-! Build three adjacent coefficient arrays for reuse by all groups. No preprocessing oracle is used. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Seed
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
variable {n m : X → ℕ} {p d s u : ℕ} [hp : Fact p.Prime]
namespace Curve
open Hankel Coding.Chirp
noncomputable section

theorem Ready.bank (h : Ready Γ n) (p d : ℕ) [hp : Fact p.Prime] :
    Strip Γ (fun x => let L := Hankel.length (rank p d (n x)) (n x); L+(L+L))
      (fun x a w => Hankel.bank (basis p d (n x)) (rootAt p d _) (n x) a w) := by
  let r := h.rank_size p d
  let rows : Ready Γ (fun x => rank p d (n x)*(rank p d (n x)*rank p d (n x))) :=
    ⟨r.count.mul (r.count.mul r.count),r.small.mul (r.small.mul r.small)⟩
  let cols : Ready Γ (fun x => 2*n x) := ⟨(Calc.const 2).mul h.count,(Bound.const 2).mul h.small⟩
  have a := table_rect (W:=fun x => headCoeff (basis p d (n x)) (rootAt p d _)) rows cols
    fun {_ _ _} t {r _} cr v _ => (streams (p:=p) (d:=d) (r:=r) (h.scope t) v cr).1
  have b := table_rect (W:=fun x => bodyCoeff (basis p d (n x)) (rootAt p d _)) rows cols
    fun {_ _ _} t {r _} cr v _ => (streams (p:=p) (d:=d) (r:=r) (h.scope t) v cr).2.1
  have c := table_rect (W:=fun x => endCoeff (basis p d (n x)) (rootAt p d _)) rows cols
    fun {_ _ _} t {r _} cr v _ => (streams (p:=p) (d:=d) (r:=r) (h.scope t) v cr).2.2
  exact a.append (b.append c)

end
end Curve

end BSV2.RAM.Gen
