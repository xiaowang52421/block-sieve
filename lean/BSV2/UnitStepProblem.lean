import BSV2.UnitStepWidth
import BSV2.LunaScaleUnitUnique

/-! The problem and its time measure specified directly in terms of the unit transition. The maximum does not test whether the output is correct. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords
variable {P : List Instr} {bits K b n R a c t : ℕ} {xs : List ℕ}

def times (b K R : ℕ) (P : List Instr) (n : ℕ) (xs : List ℕ) : Set ℕ :=
  {t | ∃ (f g : ℕ → ZMod b) (w v : Data (wordSize n K) R),
    Loaded xs w ∧ Supplies w n f g ∧ StopsAfter P w v t}

noncomputable def time (b K R : ℕ) (P : List Instr) (n : ℕ) (xs : List ℕ) : ℕ :=
  sSup (times b K R P n xs)

noncomputable abbrev worstTime (b K R : ℕ) (P : List Instr) (n : ℕ) :=
  time b K R P n [n]

def SolvesAt (b K R : ℕ) (P : List Instr) (n : ℕ) (xs : List ℕ) : Prop :=
  IsGreatest (times b K R P n xs) (time b K R P n xs) ∧
    ∀ f g : ℕ → ZMod b,
      (∃ w : Data (wordSize n K) R, Loaded xs w ∧ Supplies w n f g) ∧
      ∀ w : Data (wordSize n K) R, Loaded xs w → Supplies w n f g →
        ∃ t ≤ time b K R P n xs, ∃ v, StopsAfter P w v t ∧
          Stored v n 2 (BSV2.goal f g) ∧
          ∀ t' v', StopsAfter P w v' t' → t'=t ∧ v'=v

def Fixed (K R : ℕ) (P : List Instr) :=
  Size K R P ∧ ∀ n o, (code (wordBits n K) o).size ≤ 5 ∧
    (code (wordBits n K) o).size < wordSize n K

def Solves (b K R : ℕ) (P : List Instr) :=
  Fixed K R P ∧ ∀ n, SolvesAt b K R P n [n]

def SolvesAtResolution (b K R : ℕ) (P : List Instr) :=
  Fixed K R P ∧ ∀ n S, AtResolution.PaperRange n S → SolvesAt b K R P n [n,S]

theorem fixed_of_size (hp : Size K R P) (hw : AnswerCost b K R P 1 xs) :
    Fixed K R P :=
  ⟨hp,fun n o => macro_fits o (width_of_one hw n)⟩

end BSV2.RAM.Machine.UnitStep
