import BSV2.MeterMain

/-! The impulse table can start with every answer cell zero. Every valid execution on this input must change all the distinct physical answer addresses. -/
namespace BSV2.RAM.Machine
open BitCost FiniteWords
variable {bits R K b n a t : ℕ} {P : List Instr} {xs : List ℕ}

open Finset
variable {w v : Data (2^bits) R}

def blankOutput (w : Data (2^bits) R) : Data (2^bits) R :=
  { w with mem := fun i => if i.val % 3 = 2 then ⟨0,by positivity⟩ else w.mem i }

theorem Stored.blank {F : ℕ → ZMod b} {c : ℕ} (h : Stored w n c F) (hc : c < 2) :
    Stored (blankOutput w) n c F := by
  intro q hq
  obtain ⟨hi,hv⟩ := h q hq
  have he : cell c (key n q) % 3 ≠ 2 := by unfold cell; omega
  exact ⟨hi,by simpa only [blankOutput,ite_eq_right he] using hv⟩

theorem output_changed (hb : 2 ≤ b)
    (h : Stored v n 2 (BSV2.goal (pulse b) (pulse b))) (A : Finset ℕ)
    (hw : ∀ i, (blankOutput w).mem i ≠ v.mem i → i.val ∈ A) :
    (quotients n).card ≤ A.card := by
  refine card_le_card_of_injOn (fun q => cell 2 (key n q)) ?_ ?_
  · intro q hq
    obtain ⟨hi,hv⟩ := h q hq
    rw [pulse_goal _ (quotient_pos hq),ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hb] at hv
    have he : cell 2 (key n q) % 3 = 2 := by unfold cell; omega
    apply hw ⟨_,hi⟩
    intro hv'
    have h0 := congrArg Fin.val hv'
    rw [hv] at h0
    simp only [blankOutput,ite_eq_left he] at h0
    contradiction
  · intro q hq r hr he
    have hk : key n q = key n r := by
      change cell 2 (key n q) = cell 2 (key n r) at he
      unfold cell at he
      omega
    exact (entry_key hq).symm.trans ((congrArg (entry n) hk).trans (entry_key hr))

theorem AnswerCost.impulse (h : AnswerCost b K R P n xs) :
    ∃ (u v : Data (wordSize n K) R) (a c : ℕ), c ≤ work b K R P n xs ∧
      Measured P (blankOutput u) v a c ∧
      Stored v n 2 (BSV2.goal (pulse b) (pulse b)) := by
  obtain ⟨⟨u,hl,hf,hg⟩,hr⟩ := h.2 (pulse b) (pulse b)
  obtain ⟨a,c,hc,v,hs,ho,_⟩ := hr (blankOutput u) hl
    ⟨hf.blank (by decide),hg.blank (by decide)⟩
  exact ⟨u,v,a,c,hc,hs,ho⟩

end BSV2.RAM.Machine
