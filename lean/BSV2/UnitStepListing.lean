import BSV2.UnitStepStandalone

/-! A table generator at depth k can use a logarithmic word width in the number of inputs. Its only live input is k. The number of inputs sets the word capacity and is never supplied as a register value. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords
variable {P : List Instr} {bits K b n R a c t : ℕ} {xs : List ℕ}

variable {l k d : ℕ}

theorem depth_fit (hl : 2 ≤ l) (k d : ℕ) :
    k ≤ l^k ∧ 2^((k+1)*d) ≤ wordSize (l^k) (d+1)-1 := by
  have h : 2^k ≤ l^k := Nat.pow_le_pow_left hl _
  have hh : k ≤ Nat.log 2 (l^k+2) :=
    Nat.le_log_of_pow_le (by decide) (h.trans (Nat.le_add_right ..))
  refine ⟨Nat.lt_two_pow_self.le.trans h,Nat.le_sub_one_of_lt ?_⟩
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  unfold wordBits
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ hh))
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self d) (Nat.succ_pos k)

theorem list_program (q : Cmd) (d z : ℕ) (hl : 2 ≤ l) :
    ∃ K R, z ≤ K ∧ Fixed K R (compile q) ∧
      ∀ (k t : ℕ) (m : Mem),
        Cmd.Runs 0 (push 0 k) (2^((k+1)*d)) t m q →
        Output (compile q) K R (l^k) [k] (160*t) m := by
  obtain ⟨K,R,hK,hf,h⟩ := standalone q (d+z+1)
  refine ⟨K,R,by omega,hf,fun k t m hm => ?_⟩
  obtain ⟨hk,hw⟩ := depth_fit hl k (d+z)
  have hd := Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
    (Nat.mul_le_mul_left (k+1) (Nat.le_add_right d z))
  exact h _ _ _ _ (by simp) (by simpa using hk) (hm.expand (hd.trans hw))

end BSV2.RAM.Machine.UnitStep
