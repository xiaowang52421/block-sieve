import BSV2.PolyTapeProduct
import BSV2.LunaReachPolyProduced
import BSV2.LunaSpacePolyList
import BSV2.LunaSectionPolyReadSize

/-! The circuit decoded from the actual output words has the specified gate bound and computes the product. One command works for all lengths. -/
namespace BSV2.Appendix.Product.Tape
open Finset ShortCost
variable {R : Type} [CommRing R] {U W q u l n c A k w i d : ℕ}
  {x y : ℕ → R} {X Y : Grid R}

variable {b : ℕ} [NeZero b]

theorem Plan.Correct.decoded {P : Plan (ZMod b)} {m : RAM.Mem}
    (h : P.Correct U) (hm : ∀ i < P.length, m i = P.datum i) :
    (reconstructedPlan (b:=b) m).Correct U := by
  refine ⟨h.1.trans_eq (Plan.reconstructed_width hm).symm,fun x y i => ?_⟩
  exact (Plan.reconstructed_eval hm x y i.val (i.isLt.trans_le h.1)).trans (h.2 x y i)

def Generated (b : ℕ) : Prop :=
  ∃ (q : RAM.Cmd) (d : ℕ), ∀ U : ℕ, ∃ m,
    RAM.Cmd.Runs 0 (RAM.push 0 U) ((U+2)^d) ((U+2)^d) m q ∧
    (reconstructedPlan (b:=b) m).Correct U ∧
    (reconstructedPlan (b:=b) m).cost ≤ 2^67*U*(bits U)^34

theorem generate [Nontrivial (ZMod b)] (hl : l=2 ∨ l=3)
    {z : ZMod b} (hz : z*(l:ZMod b)=1) : Generated b := by
  obtain ⟨q,d,hq⟩ := (circuit_produced hl z).computable.generate
  refine ⟨q,d,fun U => ?_⟩
  obtain ⟨m,hr,hm⟩ := hq U
  exact ⟨m,hr,(circuit_correct hl hz U).decoded hm,
    (Plan.reconstructed_cost hm).le.trans (circuit_cost l z U)⟩

theorem generate_of_unit [Nontrivial (ZMod b)] (hl : l=2 ∨ l=3)
    (hu : IsUnit (l:ZMod b)) : Generated b := by
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv'.mp hu
  exact generate hl hz

omit [NeZero b] in
theorem Generated.bilinear (h : Generated b) (U : ℕ) :
    Bilinear (R:=ZMod b) (linearProduct U) (2^67*U*(bits U)^34) := by
  obtain ⟨_,_,hq⟩ := h
  obtain ⟨_,_,hc,hk⟩ := hq U
  exact hc.cost.mono hk

end BSV2.Appendix.Product.Tape
