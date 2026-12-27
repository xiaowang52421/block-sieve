import BSV2.UnitStepMemory

/-! The standalone interface sets unused memory and registers to zero. It runs one compiled program at all sizes with the supplied register inputs and recovers the complete output memory. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords
variable {P : List Instr} {bits K b n R a c t : ℕ} {xs : List ℕ}

def Output (P : List Instr) (K R n : ℕ) (xs : List ℕ) (t : ℕ) (out : Mem) : Prop :=
  (∃ w : Data (wordSize n K) R, Initial xs w) ∧
  ∀ w : Data (wordSize n K) R, Initial xs w →
    ∃ a ≤ t, ∃ v, StopsAfter P w v a ∧ liftMem v.mem = out ∧
      ∀ a' v', StopsAfter P w v' a' → a'=a ∧ v'=v

theorem standalone (q : Cmd) (c : ℕ) :
    ∃ K R, c ≤ K ∧ Fixed K R (compile q) ∧
      ∀ (n : ℕ) (xs : List ℕ) (t : ℕ) (out : Mem), xs.length ≤ 2 →
        (∀ x ∈ xs, x ≤ n) →
        Cmd.Runs 0 (frame 0 xs) (wordSize n c-1) t out q →
        Output (compile q) K R n xs (160*t) out := by
  let P := compile q
  let K := Machine.width 0 c P
  obtain ⟨hk,hc,hf⟩ := static c P
  refine ⟨K,slots P+2,hc,hf,fun n xs t out hx hs h => ?_⟩
  have h₀ : 5 ≤ K := hk
  have hw : 5 < wordSize n K := modulus_lt_word n K 5 hk
  have hR : xs.length ≤ slots P+2 := by omega
  refine ⟨initial_exists hR (fun x ha => (hs x ha).trans_lt (input_lt_word n K (by omega))),
    fun w hp => ?_⟩
  have hu : wordSize n c-1 ≤ wordSize n K-1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (wordBits_mono n hc)) _
  have hm : Cmd.Runs (liftMem w.mem) (frame 0 xs) (wordSize n K-1) t out q := by
    rw [hp.1]
    exact h.expand hu
  exact execute_memory hw (Nat.le_add_right ..) hp.2.2 hm

end BSV2.RAM.Machine.UnitStep
