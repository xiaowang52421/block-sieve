import BSV2.PolyFixedRecord
import BSV2.LunaSectionFixedRead
import BSV2.LunaRateFixedLinearShort

/-! Decode only the emitted words. No length-dependent or operand-dependent advice is used in the resulting linear map. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.Appendix.Gen.Emit RAM
variable {b l : ℕ} [NeZero b] {X Y : Type}
  {Γ : Gen.Emit.Frame X} {Δ : Gen.Emit.Frame Y} {f : Y → X}
  {U a d i o j W : X → ℕ}

open ShortCost

def linear (b u : ℕ) (m : Mem) (t : ℕ) (x : Fin u → ZMod b) (o : Fin (2*u)) :=
  readLinear b m t (coefficient u x) o.val

def gateLimit (u : ℕ) := 2^67*u*(bits u)^34

variable {u t : ℕ} {m : Mem} {z : ZMod b} {v : Fin u → ZMod b}

omit [NeZero b] in
theorem take_coeff (x : Fin u → ZMod b) : takeAt u (coefficient u x) = x := by
  funext i
  simp only [takeAt,coefficient,dite_eq_left i.isLt]

theorem Recorded.compute [Nontrivial (ZMod b)] (h : Recorded l z m t u v)
    (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1) :
    linear b u m t = linearProduct u v := by
  have hc := circuit_correct hl hz u
  funext x o
  refine (readLinear_eq (P:=circuit l z u) h.1 h.2 (coefficient u x) o.val
    (o.isLt.trans_le hc.1)).trans ?_
  have he := hc.2 (coefficient u v) (coefficient u x) o
  rw [take_coeff,take_coeff] at he
  exact he

theorem Recorded.feasible [Nontrivial (ZMod b)] (h : Recorded l z m t u v)
    (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1) :
    Feasible (linear b u m t) (gateLimit u) := by
  have hw := (circuit_correct hl hz u).1
  have hs := linear_short_cost (circuit l z u) (result l u (coefficient u v)) hw
  refine (hs.mono (circuit_cost l z u)).congr ?_
  exact fun x o => (readLinear_eq (P:=circuit l z u) h.1 h.2 (coefficient u x) o.val
    (o.isLt.trans_le hw)).symm

end BSV2.Appendix.Product.Tape.Fixed
