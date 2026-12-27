import BSV2.MachineIO

/-! The paper's problem on physical word addresses. Address bounds are part of the contract and each entry is a single finite-memory read. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

open FiniteWords
variable {b n K R : ℕ} {xs : List ℕ}

def Stored (w : Data M R) (n ch : ℕ) (F : ℕ → ZMod b) :=
  ∀ q ∈ quotients n, ∃ h : cell ch (key n q) < M,
    (w.mem ⟨cell ch (key n q),h⟩).val = (F q).val

def Supplies (w : Data M R) (n : ℕ) (f g : ℕ → ZMod b) :=
  Stored w n 0 (pref f) ∧ Stored w n 1 (pref g)

theorem Stored.holds {w : Data M R} {F : ℕ → ZMod b} {ch : ℕ}
    (h : Stored w n ch F) : Holds n ch F (liftMem w.mem) := by
  intro q hq
  obtain ⟨ha,he⟩ := h q hq
  exact (liftMem_at _ ⟨_,ha⟩).trans he

theorem Computes.stored (h : Computes b K R P n xs t) (hb : 2 ≤ b)
    {w : Data (wordSize n K) R} {F : ℕ → ZMod b} {ch : ℕ}
    (hc : ch < 3) (hw : Holds n ch F (liftMem w.mem)) : Stored w n ch F := by
  intro q hq
  have ha := h.fits_cell hb hc hq
  exact ⟨ha,(liftMem_at _ ⟨_,ha⟩).symm.trans (hw q hq)⟩

def Answers (b K R : ℕ) (P : List Instr) (n : ℕ) (xs : List ℕ) (T : ℕ) :=
  ∀ f g : ℕ → ZMod b,
    (∃ w : Data (wordSize n K) R, Loaded xs w ∧ Supplies w n f g) ∧
    ∀ w : Data (wordSize n K) R, Loaded xs w → Supplies w n f g →
      ∃ a ≤ T, ∃ v, Stops P w v a ∧ Stored v n 2 (BSV2.goal f g) ∧
        ∀ a' v', Stops P w v' a' → a'=a ∧ v'=v

theorem Computes.answers (h : Computes b K R P n xs t) (hb : 2 ≤ b) :
    Answers b K R P n xs t := by
  intro f g
  obtain ⟨w,hw,hf,hg⟩ := (h (pref f) (pref g)).1
  refine ⟨⟨w,hw,h.stored hb (by decide) hf,h.stored hb (by decide) hg⟩,?_⟩
  intro u hu hi
  obtain ⟨a,ha,v,he,ho,hq⟩ := h.goal f g u hu ⟨hi.1.holds,hi.2.holds⟩
  exact ⟨a,ha,v,he,h.stored hb (by decide) ho,hq⟩

end BSV2.RAM.Machine
