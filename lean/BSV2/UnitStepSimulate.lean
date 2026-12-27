import BSV2.UnitStepProblem
import BSV2.UnitStepFetch
import BSV2.LunaMovesUnitArithmetic
import BSV2.LunaEdgesUnitControl

/-! The independent execution of a fixed primitive program takes exactly as many steps as the path-sensitive cost of the compiled machine. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords
variable {P : List Instr} {bits K b n R a c t : ℕ} {xs : List ℕ}

variable {w u : WordState P bits R}

theorem one (hw : 5 < 2^bits) (h : meteredNext P w = some (u,c)) :
    run c (enter w) = some (enter u) := by
  obtain ⟨i,j,v,hf,hm,ha⟩ := fetch h
  by_cases hp : ∃ d o x y, i = Instr.op d o x y
  · obtain ⟨d,o,x,y,rfl⟩ := hp
    obtain ⟨a,b,hx,hy,hl,hs,rfl,rfl⟩ := operands hm
    exact arithmetic_run hw hf hx hy hl hs ha
  · exact control_run (fun d o x y he => hp ⟨d,o,x,y,he⟩) hf hm ha

theorem simulate (hw : 5 < 2^bits) (h : meteredRun P a w = some (u,c)) :
    run c (enter w) = some (enter u) := by
  induction a generalizing w c with
  | zero =>
    rw [meteredRun] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | succ a ih =>
    obtain ⟨v,d,t,hv,ht,rfl⟩ := unroll h
    exact run_append (one hw hv) (ih ht)

theorem measured_stop {x y : Data (2^bits) R} (hw : 5 < 2^bits)
    (h : Measured P x y a c) : StopsAfter P x y c :=
  simulate hw h

end BSV2.RAM.Machine.UnitStep
