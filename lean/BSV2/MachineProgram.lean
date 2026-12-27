import BSV2.MachineStatic
import BSV2.LunaSectionMachineWordUnique

/-! Public finite-machine contract. The instruction array has fixed contents, arithmetic is on bit vectors, and a unique stopping step and final state are guaranteed for every completion of the input tables. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

open FiniteWords
variable {b K c n S R : ℕ} {q : Cmd} {xs : List ℕ}
open AtResolution

def Stops (P : List Instr) {bits R : ℕ} (w v : Data (2^bits) R) (a : ℕ) :=
  wordArrayRun P P.toArray (show P.toArray.toList = P from List.toList_toArray) a (start P w) = some (stop P v)

def Computes (b K R : ℕ) (P : List Instr) (n : ℕ) (xs : List ℕ) (T : ℕ) :=
  ∀ F G : ℕ → ZMod b,
    (∃ w : Data (wordSize n K) R, Loaded xs w ∧ Inputs n F G (liftMem w.mem)) ∧
    ∀ w : Data (wordSize n K) R, Loaded xs w → Inputs n F G (liftMem w.mem) →
      ∃ a ≤ T, ∃ v, Stops P w v a ∧
        Holds n 2 (tableConvolution n F G) (liftMem v.mem) ∧
        ∀ a' v', Stops P w v' a' → a'=a ∧ v'=v

def Size (K R : ℕ) (P : List Instr) :=
  Fits K R P ∧
    ∀ n, Nat.log 2 (n+2) ≤ wordBits n K ∧ wordBits n K ≤ 2*K*Nat.log 2 (n+2)

def Program (b K R : ℕ) (P : List Instr) (T : ℕ → ℕ) :=
  Size K R P ∧ ∀ n, Computes b K R P n [n] (T n)

def ProgramAt (b K R : ℕ) (P : List Instr) (T : ℕ → ℕ → ℕ) :=
  Size K R P ∧ ∀ n S, PaperRange n S → Computes b K R P n [n,S] (T n S)

theorem Handles.computes (h : Handles b K R P n xs t) :
    Computes b K R P n xs t := by
  intro F G
  refine ⟨(h F G).1,fun w hl hi => ?_⟩
  obtain ⟨v,⟨a,ha,hv⟩,ho⟩ := (h F G).2 w hl hi
  obtain ⟨_,hs,_,hu⟩ := wordRuns_stop_unique_of_run (bits:=wordBits n K)
    (show P.toArray.toList = P from List.toList_toArray) hv
  exact ⟨a,ha,v,hs,ho,hu⟩

theorem program [NeZero b] {T : ℕ → ℕ} (h : TablesWithin b c T q) :
    Program b (width b c (compile q)) (slots (compile q)+1)
      (compile q) (fun n => 40*T n) := by
  obtain ⟨hf,_,hb,hu⟩ := solve_cmd h
  exact ⟨⟨hf,hb⟩,fun n => (hu n).computes⟩

theorem program_at [NeZero b] {T : ℕ → ℕ → ℕ} (h : PaperSolves b c T q) :
    ProgramAt b (width b c (compile q)) (slots (compile q)+2)
      (compile q) (fun n S => 40*T n S) := by
  obtain ⟨hf,_,hb,hu⟩ := solve_at h
  exact ⟨⟨hf,hb⟩,fun n S hs => (hu n S hs).computes⟩

end BSV2.RAM.Machine
