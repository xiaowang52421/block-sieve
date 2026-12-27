import BSV2.LunaReachNetExtBase
import BSV2.LunaSectionNet

/-! Decode a recorded multiplication and its reduction into one explicit network. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2 BSV2.RAM
noncomputable section
variable {b e l : ℕ}
  {w₁ w₂ : Mem} {v : Fin (2*e) → ZMod b} {Q : Polynomial (ZMod b)} {z : ZMod b}

def extNet (b e : ℕ) (w₁ w₂ : Mem) : Net (ZMod b) (Fin e) (Fin e) :=
  extFromNet (linearNet b (2*e) w₁ (2*e))
    (linearNet b (2*e) w₂ (startAddr (2*e)))
    (linearNet b (2*e) w₂ (secondAddr (2*e)))

theorem extNet_run (h₁ : Recorded l z w₁ (2*e) (2*e) v)
    (h₂ : Prepared l z (2*e) Q w₂) :
    (extNet b e w₁ w₂).run = extMap b e w₁ w₂ := by
  funext x
  unfold extNet
  rw [extFromNet_run,linearNet_run h₁,linearNet_run h₂.1,linearNet_run h₂.2]
  rfl

theorem extNet_size (h₁ : Recorded l z w₁ (2*e) (2*e) v)
    (h₂ : Prepared l z (2*e) Q w₂) :
    (extNet b e w₁ w₂).size ≤ gateLimit (2*e)+reduceLimit (2*e) := by
  have h₁' := linearNet_size h₁
  have h₂' := linearNet_size h₂.1
  have h₃' := linearNet_size h₂.2
  rw [extNet,extFromNet_size]
  unfold reduceLimit
  omega

end
end BSV2.Appendix.Product.Tape.Fixed

