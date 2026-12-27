import BSV2.AscendingTime

/-! Compilation on arbitrary scratch and register contents. Only register zero and the two ascending tables constrain the initial machine. -/
namespace BSV2.RAM.Ascending
open Machine Machine.UnitStep FiniteWords
open Cost Asymptotics Filter
variable {b K n R c t k : ℕ} {P : List Instr} {q : Cmd} {T a : ℕ → ℕ}

def Within (b c : ℕ) (T : ℕ → ℕ) (q : Cmd) :=
  ∀ (n : ℕ) (F G : ℕ → ZMod b) (m s : Mem),
    HoldsSorted n 0 F m → HoldsSorted n 1 G m → ∃ w,
    Cmd.Runs m (push s n) (wordSize n c-1) (T n) w q ∧
    HoldsSorted n 2 (tableConvolution n F G) w

theorem Within.run (h : Within b c T q) (hc : c ≤ K) (hk : 6 ≤ K)
    (hr : Machine.slots (compile q) ≤ R) (F G : ℕ → ZMod b)
    (w : Data (wordSize n K) R) (hl : Loaded [n] w)
    (hf : HoldsSorted n 0 F (liftMem w.mem)) (hg : HoldsSorted n 1 G (liftMem w.mem)) :
    ∃ u ≤ 160*T n, ∃ v, StopsAfter (compile q) w v u ∧
      HoldsSorted n 2 (tableConvolution n F G) (liftMem v.mem) ∧
      ∀ u' v', StopsAfter (compile q) w v' u' → u'=u ∧ v'=v := by
  obtain ⟨s,_,hs⟩ := hl.models
  obtain ⟨m,hm,ho⟩ := h n F G _ s hf hg
  have hw : wordSize n c-1 ≤ wordSize n K-1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (wordBits_mono n hc)) _
  have he : ∀ i : Fin R, (w.regs i).val = push s n i.val := fun i => (hs i).symm
  obtain ⟨u,hu,v,hv,heq,huniq⟩ := execute_memory
    (modulus_lt_word n K 5 (by omega)) hr he (hm.expand hw)
  exact ⟨u,hu,v,hv,heq.symm ▸ ho,huniq⟩

end BSV2.RAM.Ascending
