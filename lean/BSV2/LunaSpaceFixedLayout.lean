import BSV2.PolyFixedBase
import BSV2.LunaSpacePolyList
import BSV2.AppendixFill

/-! Write the public plan to a chosen address, retaining all other words. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.Appendix.Gen.Emit RAM
noncomputable section
variable {b : ℕ} {P : ℕ → Plan (ZMod b)} {X : Type} {Γ : Gen.Emit.Frame X}
  {U a : X → ℕ}

theorem brief_length (hP : Produced P) (h : Live origin Γ U) :
    Brief Γ (fun x => (P (U x)).length) := by
  have hw := hP.width h
  have hd := hP.depth h
  exact ((Brief.const 2).add (((((Brief.const 3).mul hd).mul hw).mul (.const 6)).mul (.const 2))).add
    ((hw.mul (.const (2^32))).mul (.const 2))

theorem frozen_length (hP : Produced P) (h : Live origin Γ U) :
    Frozen Γ (fun x => (P (U x)).length) :=
  fun _ _ _ t => (brief_length hP (h.trans t)).num

theorem write_table (hP : Produced P) (h : Live origin Γ U) (ha : Frozen Γ a) :
    Task Γ (fun _ => 1) (fun x m => Keeps (a x) (P (U x)).length (Γ.mem x) m ∧
      ArrayAt m (a x) (P (U x)).length (P (U x)).datum) := by
  have hl := brief_length hP h
  have hb : Budget Γ (fun _ => 1) (fun x => (P (U x)).length) :=
    Budget.short hl.short (fun _ => le_rfl)
  refine Task.fill ha hl.num (fun _ => le_rfl) hb (fun x => (P (U x)).datum) ?_
  intro Y Δ f p i hi hil _
  exact (hP.datum_brief (h.trans p) ⟨hi,(p.short hl.short).mono (fun y => (hil y).le)⟩).num

end
end BSV2.Appendix.Product.Tape.Fixed
