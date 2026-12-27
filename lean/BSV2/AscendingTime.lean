import BSV2.LunaReachAscendingBase
import BSV2.UnitStepStandalone
import BSV2.LunaMovesTables

/-! Two consecutive arrays of ascending quotient values, followed by a consecutive result array. Every legal completion of the remaining memory and registers is admitted. The maximum is over stopping times without an output test. -/
namespace BSV2.RAM.Ascending
open Machine Machine.UnitStep FiniteWords
open Cost Asymptotics Filter
variable {b K n R c t k : ℕ} {P : List Instr} {q : Cmd} {T a : ℕ → ℕ}

def elapsed (b K R : ℕ) (P : List Instr) (n : ℕ) : Set ℕ :=
  {u | ∃ (F G : ℕ → ZMod b) (w v : Data (wordSize n K) R),
    Loaded [n] w ∧ HoldsSorted n 0 F (liftMem w.mem) ∧ HoldsSorted n 1 G (liftMem w.mem) ∧
    StopsAfter P w v u}

noncomputable def maximum (b K R : ℕ) (P : List Instr) (n : ℕ) := sSup (elapsed b K R P n)

def AnswersAt (b K R : ℕ) (P : List Instr) (n t : ℕ) :=
  ∀ F G : ℕ → ZMod b,
    (∃ w : Data (wordSize n K) R, Loaded [n] w ∧
      HoldsSorted n 0 F (liftMem w.mem) ∧ HoldsSorted n 1 G (liftMem w.mem)) ∧
    ∀ w : Data (wordSize n K) R, Loaded [n] w →
      HoldsSorted n 0 F (liftMem w.mem) → HoldsSorted n 1 G (liftMem w.mem) →
      ∃ u ≤ t, ∃ v, StopsAfter P w v u ∧
        HoldsSorted n 2 (tableConvolution n F G) (liftMem v.mem) ∧
        ∀ u' v', StopsAfter P w v' u' → u'=u ∧ v'=v

def ComputesAll (b K R : ℕ) (P : List Instr) :=
  Fixed K R P ∧ ∀ n, IsGreatest (elapsed b K R P n) (maximum b K R P n) ∧
    AnswersAt b K R P n (maximum b K R P n)

theorem AnswersAt.upper (h : AnswersAt b K R P n t) {u : ℕ} (hu : u ∈ elapsed b K R P n) :
    u ≤ t := by
  obtain ⟨F,G,w,v,hl,hf,hg,hs⟩ := hu
  obtain ⟨_,ht,_,_,_,he⟩ := (h F G).2 w hl hf hg
  exact (he _ _ hs).1.le.trans ht

theorem AnswersAt.tight (h : AnswersAt b K R P n t) :
    IsGreatest (elapsed b K R P n) (maximum b K R P n) ∧
    AnswersAt b K R P n (maximum b K R P n) ∧ maximum b K R P n ≤ t := by
  have hb : BddAbove (elapsed b K R P n) := ⟨t,fun _ hu => h.upper hu⟩
  have hn : (elapsed b K R P n).Nonempty := by
    obtain ⟨w,hl,hf,hg⟩ := (h 0 0).1
    obtain ⟨u,_,v,hs,_⟩ := (h 0 0).2 w hl hf hg
    exact ⟨u,0,0,w,v,hl,hf,hg,hs⟩
  have hm : IsGreatest (elapsed b K R P n) (maximum b K R P n) :=
    ⟨Nat.sSup_mem hn hb,fun _ he => le_csSup hb he⟩
  refine ⟨hm,fun F G => ⟨(h F G).1,?_⟩,h.upper hm.1⟩
  intro w hl hf hg
  obtain ⟨u,_,v,hs,ho,he⟩ := (h F G).2 w hl hf hg
  exact ⟨u,hm.2 ⟨F,G,w,v,hl,hf,hg,hs⟩,v,hs,ho,he⟩

end BSV2.RAM.Ascending
