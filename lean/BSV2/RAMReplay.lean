import BSV2.RAMTape

/-! Linear-time execution of a precomputed gate table. The theorem
accounts for the interpreter, including all address arithmetic and
indirect reads. It separates that job from producing the table. -/
namespace BSV2.RAM.Tape
open Expr Planes
variable {b L B i j p d t N : ℕ} {m w : Mem} {g : Fin N → Row b} {z : ℕ → V b L}

theorem Recorded.stable (hg : Recorded m t g) (hc : t+4*N ≤ d)
    (hw : Keeps d i m w) : Recorded w t g := by
  intro j r hr
  rw [hw _ (Or.inl (by have := j.isLt; omega)),hg _ _ hr]

theorem Prefix.append {a : ℕ} (hp : Prefix m d (p+j) z) (ha : Rep (z (p+j)) a) :
    Prefix (write m (d+p+j) a) d (p+(j+1)) z := by
  intro i hi
  rcases eq_or_ne i (p+j) with rfl|hne
  · rw [write,ite_eq_left (by omega)]
    exact ha
  · rw [write,ite_eq_right (by omega)]
    exact hp i (by omega)

theorem replay [NeZero b] (h : Room b L B t d p N) (s : Mem)
    (hg : Recorded m t g) (hp : Prefix m d p z) (valid : Valid p g z) :
    ∃ w, Cmd.Runs m (regs s L t d p N) B (3+N*perGate b) w (run b) ∧
      Keeps (d+p) N m w ∧ Prefix w d (p+N) z := by
  let I (j : ℕ) (w : Mem) := Keeps (d+p) j m w ∧ Prefix w d (p+j) z
  have ha : Runs m (regs s L t d p N) B 1 N (reg 0) :=
    slot_ok m _ rfl (by have := h.data; omega)
  have hz : I 0 m := ⟨Keeps.refl _ _ _,hp⟩
  have hs (j : ℕ) (hj : j < N) (w : Mem) (hw : I j w) :
      ∃ w', Cmd.Runs w (push (regs s L t d p N) j) B (6+Operation.cost b 8 11) w' (step b)
        ∧ I (j+1) w' := by
    obtain ⟨hb,hz'⟩ := valid ⟨j,hj⟩
    obtain ⟨a,ha',hrep⟩ := step_ok h s (hg.stable h.code hw.1) ⟨j,hj⟩ hb hw.2
    refine ⟨_,ha',hw.1.write_next a,hw.2.append ?_⟩
    exact hz'.symm ▸ hrep
  obtain ⟨w,hw,hi⟩ := Cmd.repeat_const ha I hz hs
  refine ⟨w,hw.mono ?_,hi⟩
  unfold perGate
  exact le_of_eq (by ring)

/-- Address values and reads of the live inputs are preserved across
a batch. A finished word simultaneously certifies all L coefficients. -/
theorem replay_read [NeZero b] (h : Room b L B t d p N) (s : Mem)
    (hg : Recorded m t g) (hp : Prefix m d p z) (valid : Valid p g z) :
    let result := Cmd.eval m (regs s L t d p N) (run b)
    result.ticks ≤ 3+N*perGate b ∧ result.peak ≤ B ∧ result.valid = true ∧
      Recorded result.out t g ∧
      (∀ i < p, result.out (d+i) = m (d+i)) ∧
      ∀ i < p+N, ∀ a : ZMod b, ∀ j : Fin L,
        (result.out (d+i)).testBit (a.val*L+j.val) = true ↔ z i j = a := by
  obtain ⟨w,hw,hk,hz⟩ := replay h s hg hp valid
  dsimp only
  rw [hw.1]
  exact ⟨hw.2.1,hw.2.2.1,hw.2.2.2,hg.stable h.code hk,
    fun _ hi => hk _ (Or.inl (by omega)),fun i hi => (hz i hi).2⟩

end BSV2.RAM.Tape
