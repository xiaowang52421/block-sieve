import BSV2.LunaMovesGridHeader
import BSV2.LunaSpaceGridPassLayout

/-! Coefficient banks survive writes above their endpoint. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit Gen Finset
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {z : WideJob p d b} {v : Request} {a c : ℕ} {m w : Mem}

theorem prep_retain (h : preparedAt z v a m) (hw : Above c m w)
    (hc : endBank z v a ≤ c) : preparedAt z v a w := by
  let r := aux z v
  let s := samples z v
  have persist {t : ℕ} {W : Hankel.Labels r → ℕ → ZMod (p^(d+1))}
      (hk : Hankel.StoredAt m t (2*s) W) (he : t+Hankel.length r s ≤ c) :
      Hankel.StoredAt w t (2*s) W := by
    intro i j hj
    exact (hw.read ((Nat.add_lt_add_left
      (Appendix.Product.Machine.linear_lt i.isLt hj) t).trans_le he)).trans (hk _ _ hj)
  exact ⟨persist h.1 (((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans hc),
    persist h.2.1 ((Nat.le_add_right ..).trans hc),persist h.2.2 hc⟩

variable {X : Type} {Ξ : Scope X} {u : X → WideJob p d b}
  {q : X → Request} {s l loc : X → ℕ}

theorem Survey.fast_end (h : Survey Ξ u q s l) (ha : Calc Ξ loc) :
    Calc Ξ (fun x => endBank (u x) (q x) (loc x)) := by
  have c := (Calc.const 2).mul h.bands_count.count
  have k := (h.extension.count.mul (h.extension.count.mul h.extension.count)).mul c
  exact ((ha.add k).add k).add k

end
end BSV2.RAM.GridRun.Job.WideJob
