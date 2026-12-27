import BSV2.RecoverExecute

/-! The register layouts for a resolution supplied at the input boundary. -/
namespace BSV2.RAM.AtResolution
open Cost

def saved (s : Mem) (a n : ℕ) :=
  let u := push (push (push (push s n) (parameter n)) n) a
  push (Lookup.start u (scratch n) n a) n.sqrt

def after (s : Mem) (a n S : ℕ) :=
  Lookup.params (saved s a n) (scratch n) n S

def done (s : Mem) (a n S : ℕ) :=
  Preparation.fullRegs (saved s a n) (scratch n) n S

def context (s : Mem) (a n S : ℕ) := Recovery.board (done s a n S) n S

theorem after_eq (s : Mem) (a : ℕ → ℕ) (n : ℕ) :
    after s (a n) n (resolution a n) = afterInit s a n := rfl

theorem saved_eq (s : Mem) (a : ℕ → ℕ) (n : ℕ) :
    saved s (a n) n = Preparation.saved s a n := rfl

theorem done_eq (s : Mem) (a : ℕ → ℕ) (n : ℕ) :
    done s (a n) n (resolution a n) = Preparation.doneRegs s a n := rfl

theorem context_eq (s : Mem) (a : ℕ → ℕ) (n : ℕ) :
    context s (a n) n (resolution a n) = Recovery.context s a n := rfl

end BSV2.RAM.AtResolution
