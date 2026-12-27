import BSV2.MachineRuntime

/-! A storage-independent sanity check on the machine contract. The impulse input forces every output cell to be representable, even without using the compiler's chosen word constant. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

open FiniteWords Finset
variable {b n q K R : ℕ} {xs : List ℕ}

def pulse (b : ℕ) (i : ℕ) : ZMod b := if i=1 then 1 else 0

theorem pulse_goal (b : ℕ) (hq : 0 < q) : goal (pulse b) (pulse b) q = 1 := by
  have h : 1 ∈ initial q := mem_initial.mpr ⟨by decide,hq⟩
  unfold goal
  rw [sum_eq_single_of_mem 1 h]
  · rw [sum_eq_single_of_mem 1 h]
    · simp [pulse,hq.ne']
    · intro j _ hj
      simp [pulse,hj]
  · intro i _ hi
    simp [pulse,hi]

theorem Computes.fits_cell (h : Computes b K R P n xs t) (hb : 2 ≤ b)
    {ch : ℕ} (hc : ch < 3) (hq : q ∈ quotients n) :
    cell ch (key n q) < wordSize n K := by
  let f := pulse b
  have hf : OnTable n (pref f) (pref f) := fun _ _ => rfl
  obtain ⟨⟨w,hw,hi⟩,hs⟩ := h (pref f) (pref f)
  obtain ⟨a,_,v,_,ho,_⟩ := hs w hw hi
  have H := ho q hq
  rw [tableConvolution_eq hf hf hq,pref_dir,pulse_goal b (quotient_pos hq)] at H
  have hu : (1:ZMod b).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hb]
  rw [hu] at H
  by_contra he
  have hn : ¬ cell 2 (key n q) < wordSize n K := by unfold cell at *; omega
  rw [liftMem,dite_eq_right hn] at H
  contradiction

theorem Computes.goal (h : Computes b K R P n xs t)
    (f g : ℕ → ZMod b) (w : Data (wordSize n K) R)
    (hw : Loaded xs w) (hi : Inputs n (pref f) (pref g) (liftMem w.mem)) :
    ∃ a ≤ t, ∃ v, Stops P w v a ∧
      Holds n 2 (BSV2.goal f g) (liftMem v.mem) ∧
      ∀ a' v', Stops P w v' a' → a'=a ∧ v'=v := by
  obtain ⟨a,ha,v,he,ho,hu⟩ := (h (pref f) (pref g)).2 w hw hi
  refine ⟨a,ha,v,he,?_,hu⟩
  intro q hq
  rw [ho q hq,tableConvolution_eq (f:=f) (g:=g) (fun _ _ => rfl) (fun _ _ => rfl) hq,pref_dir]

end BSV2.RAM.Machine
