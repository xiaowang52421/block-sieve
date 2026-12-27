import BSV2.UnitStepExact
import BSV2.LunaMovesTables

/-! The unit-step contract with arbitrary physical quotient tables. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords
variable {b K R n M ch : ℕ} {P : List Instr} {xs : List ℕ}

theorem any_tables_prefix (n : ℕ) (F G : ℕ → ZMod b) :
    ∃ f g : ℕ → ZMod b, OnTable n F (pref f) ∧ OnTable n G (pref g) :=
  ⟨tableDelta F, tableDelta G, tableDelta_onTable F, tableDelta_onTable G⟩

theorem stored_iff_onTable {w : Data M R} {F G : ℕ → ZMod b} (h : OnTable n F G) :
    Stored w n ch F ↔ Stored w n ch G := by
  constructor
  · intro hw q hq
    obtain ⟨ha,he⟩ := hw q hq
    exact ⟨ha,he.trans (congrArg ZMod.val (h q hq))⟩
  · intro hw q hq
    obtain ⟨ha,he⟩ := hw q hq
    exact ⟨ha,he.trans (congrArg ZMod.val (h q hq).symm)⟩

theorem convolution_prefix (F G : ℕ → ZMod b) :
    OnTable n (tableConvolution n F G) (BSV2.goal (tableDelta F) (tableDelta G)) := by
  intro q hq
  rw [tableConvolution_eq (tableDelta_onTable F) (tableDelta_onTable G) hq, BSV2.pref_dir]

def tableTimes (b K R : ℕ) (P : List Instr) (n : ℕ) (xs : List ℕ) : Set ℕ :=
  {t | ∃ (F G : ℕ → ZMod b) (w v : Data (wordSize n K) R),
    Loaded xs w ∧ Stored w n 0 F ∧ Stored w n 1 G ∧ StopsAfter P w v t}

noncomputable def tableTime (b K R : ℕ) (P : List Instr) (n : ℕ) (xs : List ℕ) :=
  sSup (tableTimes b K R P n xs)

theorem tableTimes_eq_times (b K R : ℕ) (P : List Instr) (n : ℕ) (xs : List ℕ) :
    tableTimes b K R P n xs = times b K R P n xs := by
  ext t
  constructor
  · rintro ⟨F,G,w,v,hl,hf,hg,ht⟩
    exact ⟨tableDelta F,tableDelta G,w,v,hl,
      ⟨(stored_iff_onTable (tableDelta_onTable F)).mp hf,
       (stored_iff_onTable (tableDelta_onTable G)).mp hg⟩,ht⟩
  · rintro ⟨f,g,w,v,hl,hs,ht⟩
    exact ⟨pref f,pref g,w,v,hl,hs.1,hs.2,ht⟩

theorem tableTime_eq_time (b K R : ℕ) (P : List Instr) (n : ℕ) (xs : List ℕ) :
    tableTime b K R P n xs = time b K R P n xs := by
  rw [tableTime, tableTimes_eq_times, time]

theorem worstTime_eq_tableTime (b K R : ℕ) (P : List Instr) (n : ℕ) :
    worstTime b K R P n = tableTime b K R P n [n] :=
  (tableTime_eq_time b K R P n [n]).symm

def TableSolvesAt (b K R : ℕ) (P : List Instr) (n : ℕ) (xs : List ℕ) : Prop :=
  IsGreatest (tableTimes b K R P n xs) (tableTime b K R P n xs) ∧
    ∀ F G : ℕ → ZMod b,
      (∃ w : Data (wordSize n K) R, Loaded xs w ∧ Stored w n 0 F ∧ Stored w n 1 G) ∧
      ∀ w : Data (wordSize n K) R, Loaded xs w → Stored w n 0 F → Stored w n 1 G →
        ∃ t ≤ tableTime b K R P n xs, ∃ v, StopsAfter P w v t ∧
          Stored v n 2 (tableConvolution n F G) ∧
          ∀ t' v', StopsAfter P w v' t' → t'=t ∧ v'=v

theorem SolvesAt.tables (h : SolvesAt b K R P n xs) : TableSolvesAt b K R P n xs := by
  unfold TableSolvesAt
  rw [tableTimes_eq_times, tableTime_eq_time]
  refine ⟨h.1,fun F G => ?_⟩
  have hf := tableDelta_onTable (n:=n) F
  have hg := tableDelta_onTable (n:=n) G
  obtain ⟨⟨w,hl,hs⟩,hh⟩ := h.2 (tableDelta F) (tableDelta G)
  refine ⟨⟨w,hl,(stored_iff_onTable hf).mpr hs.1,(stored_iff_onTable hg).mpr hs.2⟩,?_⟩
  intro u hu huF huG
  obtain ⟨t,ht,v,hv,ho,he⟩ := hh u hu
    ⟨(stored_iff_onTable hf).mp huF,(stored_iff_onTable hg).mp huG⟩
  have hc := convolution_prefix (n:=n) F G
  exact ⟨t,ht,v,hv,(stored_iff_onTable hc).mpr ho,he⟩

theorem Solves.tables (h : Solves b K R P) :
    Fixed K R P ∧ ∀ n, TableSolvesAt b K R P n [n] :=
  ⟨h.1,fun n => (h.2 n).tables⟩

end BSV2.RAM.Machine.UnitStep
