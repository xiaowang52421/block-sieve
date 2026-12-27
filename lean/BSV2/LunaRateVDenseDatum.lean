import BSV2.LunaReachPolyProduced
import BSV2.PolyFixedRecord

/-! A polynomial bound on every word of the generated physical plan. -/
namespace BSV2.Appendix.Product.Tape.Fixed

open BSV2.Appendix.Gen.Emit
noncomputable section

theorem circuit_datum_bound {b l : ℕ} [NeZero b] (hl : l=2 ∨ l=3) (z : ZMod b) :
    ∃ d : ℕ, ∀ u i, i < page u → (circuit l z u).datum i ≤ (u+2)^d := by
  let X := Σ u : ℕ, Fin (page u)
  let Γ := origin.pull (fun x : X => x.1)
  let idx := fun x : X => x.2.val
  let Δ := Γ.push idx
  have p : Live origin Δ (fun x : X => x.1) :=
    (origin.restrict (fun x : X => x.1)).live.trans (Γ.extend idx).live
  have hP := circuit_produced hl z
  have hlen := brief_length hP p
  have hi : Short Δ idx := hlen.short.mono (fun x => by
    change x.2.val ≤ (circuit l z x.1).length
    exact (Fin.isLt x.2).le)
  have hw : Wide Δ idx := hi.larger Δ.le
  have hidx : Brief Δ idx := ⟨(Frozen.reg 0 hw (fun _ => rfl)).num,hi⟩
  have hdata := (hP.datum_brief p hidx).num.wide
  obtain ⟨d,hd⟩ := hdata
  exact ⟨d,fun u i hi => hd ⟨u,⟨i,hi⟩⟩⟩

end
end BSV2.Appendix.Product.Tape.Fixed

