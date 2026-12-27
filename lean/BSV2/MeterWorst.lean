import BSV2.MeterRun

/-! The maximum primitive cost is over all legal input states. Neither a time oracle nor the output assertion appears in the maximizing set. -/
namespace BSV2.RAM.Machine
open BitCost FiniteWords
variable {bits R K b n a t : ℕ} {P : List Instr} {xs : List ℕ}

def costs (b K R : ℕ) (P : List Instr) (n : ℕ) (xs : List ℕ) : Set ℕ :=
  {c | ∃ (f g : ℕ → ZMod b) (w v : Data (wordSize n K) R) (a : ℕ),
    Loaded xs w ∧ Supplies w n f g ∧ Measured P w v a c}

noncomputable def work (b K R : ℕ) (P : List Instr) (n : ℕ) (xs : List ℕ) :=
  sSup (costs b K R P n xs)

theorem cost_time {c : ℕ} (hc : c ∈ costs b K R P n xs) :
    ∃ a ∈ stoppingTimes b K R P n xs, a ≤ c ∧ c ≤ 4*a := by
  obtain ⟨f,g,w,v,a,hl,⟨hf,hg⟩,hs⟩ := hc
  obtain ⟨h,ha,hb⟩ := hs.stops
  exact ⟨a,⟨pref f,pref g,w,v,hl,⟨hf.holds,hg.holds⟩,h⟩,ha,hb⟩

theorem Computes.primitive_cost (h : Computes b K R P n xs t) (hb : 2 ≤ b) :
    IsGreatest (costs b K R P n xs) (work b K R P n xs) ∧
      sSup (stoppingTimes b K R P n xs) ≤ work b K R P n xs ∧
      work b K R P n xs ≤ 4 * sSup (stoppingTimes b K R P n xs) := by
  have ht := h.attained
  have hu : ∀ c ∈ costs b K R P n xs, c ≤ 4 * sSup (stoppingTimes b K R P n xs) := by
    intro c hc
    obtain ⟨a,ha,_,hh⟩ := cost_time hc
    exact hh.trans (Nat.mul_le_mul_left 4 (ht.2 ha))
  have hsu : BddAbove (costs b K R P n xs) := ⟨_,fun c hc => hu c hc⟩
  have hh := ht.1
  rw [← h.physical hb] at hh
  obtain ⟨f,g,w,v,hl,hi,hs,_⟩ := hh
  obtain ⟨c,hc,ha,_⟩ := hs.measured
  rw [h.physical hb] at ha
  have hm : c ∈ costs b K R P n xs := ⟨f,g,w,v,_,hl,hi,hc⟩
  have hm' : work b K R P n xs ∈ costs b K R P n xs := Nat.sSup_mem ⟨c,hm⟩ hsu
  exact ⟨⟨hm',fun _ h' => le_csSup hsu h'⟩,ha.trans (le_csSup hsu hm),hu _ hm'⟩

def AnswerCost (b K R : ℕ) (P : List Instr) (n : ℕ) (xs : List ℕ) :=
  IsGreatest (costs b K R P n xs) (work b K R P n xs) ∧
    ∀ f g : ℕ → ZMod b,
      (∃ w : Data (wordSize n K) R, Loaded xs w ∧ Supplies w n f g) ∧
      ∀ w : Data (wordSize n K) R, Loaded xs w → Supplies w n f g →
        ∃ a c, c ≤ work b K R P n xs ∧ ∃ v, Measured P w v a c ∧
          Stored v n 2 (BSV2.goal f g) ∧
          ∀ a' c' v', Measured P w v' a' c' → a'=a ∧ v'=v ∧ c'=c

theorem Computes.by_cost (h : Computes b K R P n xs t) (hb : 2 ≤ b) :
    AnswerCost b K R P n xs := by
  have ht := (h.primitive_cost hb).1
  refine ⟨ht,fun f g => ⟨(h.answers hb f g).1,?_⟩⟩
  intro w hl hi
  obtain ⟨a,_,v,hs,ho,_⟩ := (h.answers hb f g).2 w hl hi
  obtain ⟨c,hc,_⟩ := hs.measured
  exact ⟨a,c,ht.2 ⟨f,g,w,v,a,hl,hi,hc⟩,v,hc,ho,fun _ _ _ he => hc.unique he⟩

end BSV2.RAM.Machine
