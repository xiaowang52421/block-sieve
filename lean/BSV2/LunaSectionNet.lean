import BSV2.LunaSectionNetPlan
import BSV2.LunaSectionNetData

/-! Decode an explicit fixed-operand network from the materialized table. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.RAM

def linearNet (b u : ℕ) (m : Mem) (t : ℕ) : Net (ZMod b) (Fin u) (Fin (2*u)) :=
  let Q := reconstructedPlan (b:=b) (fun i => m (t+i))
  planNet Q (fun i => (m (slot (t+Q.length) Q.width Q.depth+i) : ZMod b)) u

variable {b l u t : ℕ} {z : ZMod b} {m : Mem} {v : Fin u → ZMod b}

theorem linearNet_run (h : Recorded l z m t u v) :
    (linearNet b u m t).run = linear b u m t := by
  funext x o
  exact planNet_run _ _ h.net_width x o

theorem linearNet_size (h : Recorded l z m t u v) :
    (linearNet b u m t).size ≤ gateLimit u := by
  exact (planNet_size _ _ _).trans h.net_cost

end BSV2.Appendix.Product.Tape.Fixed