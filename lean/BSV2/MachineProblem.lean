import BSV2.MachinePhysical

/-! The actual worst-case cost is attained by physical prefix tables. The public problem statement uses the original double sum, not a table interpolation. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

open FiniteWords
variable {b n K R : ℕ} {xs : List ℕ}

def physicalTimes (b K R : ℕ) (P : List Instr) (n : ℕ) (xs : List ℕ) : Set ℕ :=
  {a | ∃ (f g : ℕ → ZMod b) (w v : Data (wordSize n K) R),
    Loaded xs w ∧ Supplies w n f g ∧ Stops P w v a ∧ Stored v n 2 (BSV2.goal f g)}

theorem Computes.physical (h : Computes b K R P n xs t) (hb : 2 ≤ b) :
    physicalTimes b K R P n xs = stoppingTimes b K R P n xs := by
  ext a
  constructor
  · rintro ⟨f,g,w,v,hl,⟨hf,hg⟩,hs,_⟩
    exact ⟨pref f,pref g,w,v,hl,⟨hf.holds,hg.holds⟩,hs⟩
  · rintro ⟨F,G,w,v,hl,⟨hf,hg⟩,hs⟩
    have hf' : Holds n 0 (pref (tableDelta F)) (liftMem w.mem) :=
      fun z hz => by rw [hf z hz,tableDelta_onTable F z hz]
    have hg' : Holds n 1 (pref (tableDelta G)) (liftMem w.mem) :=
      fun z hz => by rw [hg z hz,tableDelta_onTable G z hz]
    obtain ⟨y,_,u,_,ho,hu⟩ := h.goal (tableDelta F) (tableDelta G) w hl ⟨hf',hg'⟩
    have he := (hu _ _ hs).2
    rw [← he] at ho
    exact ⟨_,_,w,v,hl,⟨h.stored hb (by decide) hf',h.stored hb (by decide) hg'⟩,
      hs,h.stored hb (by decide) ho⟩

def Solution (b K R : ℕ) (P : List Instr) : Prop :=
  Size K R P ∧ ∀ n, Answers b K R P n [n] (worst b K R P n) ∧
    IsGreatest (physicalTimes b K R P n [n]) (worst b K R P n)

theorem Exact.solution (h : Exact b K R P) (hb : 2 ≤ b) : Solution b K R P := by
  refine ⟨h.1.1,fun n => ⟨(h.1.2 n).answers hb,?_⟩⟩
  rw [(h.1.2 n).physical hb]
  exact (h.1.2 n).attained

end BSV2.RAM.Machine
