import BSV2.UnitStepSimulate

/-! The exact stopping times of the primitive machine are precisely the successful measured costs on legal inputs. Correctness is proved for every initial completion. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords
variable {P : List Instr} {bits K b n R a c t : ℕ} {xs : List ℕ}

theorem times_eq (hw : 5 < wordSize n K) (h : AnswerCost b K R P n xs) :
    times b K R P n xs = costs b K R P n xs := by
  ext t
  constructor
  · rintro ⟨f,g,w,v,hl,hi,ht⟩
    obtain ⟨a,c,_,y,hm,_⟩ := (h.2 f g).2 w hl hi
    obtain ⟨rfl,rfl⟩ := (measured_stop hw hm).unique ht
    exact ⟨f,g,w,_,a,hl,hi,hm⟩
  · rintro ⟨f,g,w,v,a,hl,hi,hm⟩
    exact ⟨f,g,w,v,hl,hi,measured_stop hw hm⟩

theorem solve_at (hw : 5 < wordSize n K) (h : AnswerCost b K R P n xs) :
    SolvesAt b K R P n xs ∧ time b K R P n xs = work b K R P n xs := by
  have ht : time b K R P n xs = work b K R P n xs := by
    rw [time,times_eq hw h,work]
  refine ⟨⟨?_,fun f g => ⟨(h.2 f g).1,?_⟩⟩,ht⟩
  · rw [ht,times_eq hw h]
    exact h.1
  intro w hl hi
  obtain ⟨a,c,hc,y,hm,ho,_⟩ := (h.2 f g).2 w hl hi
  have hs := measured_stop hw hm
  exact ⟨c,hc.trans_eq ht.symm,y,hs,ho,fun _ _ he => hs.unique he⟩

theorem solved (h : RunsProblem b K R P) :
    Solves b K R P ∧ worstTime b K R P = totalWork b K R P := by
  have ht (n : ℕ) := solve_at (width h n) (h.2 n).1
  exact ⟨⟨fixed_of_size h.1.1 (h.2 1).1,fun n => (ht n).1⟩,funext fun n => (ht n).2⟩

end BSV2.RAM.Machine.UnitStep
