import BSV2.GenFlatStrip
import BSV2.LunaScaleVDenseBlock
import BSV2.LunaReachVDenseBrief
import BSV2.LunaRateVDenseDatum

/-! Transfer the fixed multiplier compiler to any live RAM scope. The table and final vector are queried at their actual offsets. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.RAM BSV2.RAM.Gen BSV2.Appendix.Gen.Emit
variable {X : Type} {Γ : Scope X} {b l : ℕ} [NeZero b] {z : ZMod b}
  {n u d t B T : X → ℕ} {P Q : X → Mem → Prop} {q : Cmd}
  {v : ∀ x, Fin (u x) → ZMod b}

theorem extract (hl : l=2 ∨ l=3) (h : SourceRuns P u d B T q Q) (p : InputBlock Γ n P)
    (hu : DenseValue Γ u) (cd : RAM.Gen.Calc Γ d)
    (hs : Short Γ.toFrame B) (ht : Short Γ.toFrame T)
    (ha : DenseValue Γ t) (hr : ∀ x w, Q x w → Recorded l z w (t x) (u x) (v x)) :
    Strip Γ (fun x => room (u x)) (fun x a w => Recorded l z w a (u x) (v x)) := by
  obtain ⟨k,hk⟩ := circuit_datum_bound hl z
  have pg := dense_page hu.1 hu.2
  have hw := dense_width hu.1 hu.2
  have hd := dense_depth hu.1 hu.2
  have hb := dense_base ha.1 ha.2 hu.1 hu.2
  have hp := h.strip (F:=fun x => (circuit l z (u x)).datum) p hu.1 cd hs ht
    ha.1 pg.1 pg.2 (((hu.2.add (.const 2)).raised k).larger Γ.le)
    (fun x => hk (u x)) (fun x w hx => (hr x w hx).1)
  have hv := h.strip (F:=fun x i => (result l (u x) (coefficient (u x) (v x)) i).val)
    p hu.1 cd hs ht hb.1 hw.1 hw.2 (Bound.const b)
    (fun _ _ _ => (ZMod.val_lt _).le) (fun x w hx => (hr x w hx).2)
  exact record_strip (hd.mul hw).1 (hd.mul hw).2 hp hv

end BSV2.Appendix.Product.Tape.Fixed
