import BSV2.MachineTransfer
import BSV2.LunaSelectLowerCmd
import BSV2.LunaSpaceMachineAct
import BSV2.LunaRateMachineProof

/-! The compiler is fixed by the finite syntax. It uses no input values, cost bounds or witnesses to choose its instructions. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

def compile (q : Cmd) := flatten (structured q) 0

theorem path_simulation (M R : ℕ) : Simulates M R := by
  intro a s i j w u
  exact act_ok

theorem compile_of_expressions (he : ExprRuns) (q : Cmd) : Compiles q (compile q) := by
  refine transfer (P:=compile q) (cmdCode_ok he q) ?_ path_simulation
  intro s v M h hp hv
  exact flatten_ok h hp hv

end BSV2.RAM.Machine
