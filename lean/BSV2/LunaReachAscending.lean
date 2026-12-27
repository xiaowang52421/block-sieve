import BSV2.LunaReachAscendingTransfer

/-! Physical unpacking and packing of the increasing-order quotient tables. -/
namespace BSV2.RAM.Ascending

def unpack : Cmd :=
  .save computeRoot (.save countE
    (.seq (copyLoop (extE 0) (oldE 0)) (copyLoop (extE 1) (oldE 1))))

def pack : Cmd :=
  .save computeRoot (.save countE (copyLoop (oldE 2) (extE 2)))

private theorem root_room {n B : ℕ} (hB : (n+2)^10 ≤ B) : (n+1)^2 ≤ B :=
  (Nat.pow_le_pow_left (by omega : n+1 ≤ n+2) 2).trans
    ((Nat.pow_le_pow_right (by omega : 0 < n+2) (by decide : 2 ≤ 10)).trans hB)

private theorem sorted_word {b n ch B : ℕ} [NeZero b] {F : ℕ → ZMod b} {m : Mem}
    (hb : b ≤ B) (h : HoldsSorted n ch F m) :
    ∀ i < slots n, m (outside n ch i) ≤ B := by
  intro i hi
  have hi' : i+1 ∈ initial (slots n) := mem_initial.mpr ⟨by omega,by omega⟩
  rw [show outside n ch i = addr n ch (i+1) from rfl, h (i+1) hi']
  exact (ZMod.val_lt _).le.trans hb

private theorem old_word {b n ch B : ℕ} [NeZero b] {F : ℕ → ZMod b} {m : Mem}
    (hb : b ≤ B) (h : Holds n ch F m) :
    ∀ i < slots n, m (inside n ch i) ≤ B := by
  intro i hi
  have hi' : i+1 ∈ initial (slots n) := mem_initial.mpr ⟨by omega,by omega⟩
  have ht := sortedSlot_mem hi'
  have he := h _ (entry_mem ht)
  rw [key_entry ht] at he
  change m (cell ch (sortedSlot n (i+1))) ≤ B
  rw [he]
  exact (ZMod.val_lt _).le.trans hb

theorem unpack_ok {b n B : ℕ} [NeZero b] (_hb : 2 ≤ b) (hB : (n+2)^10 ≤ B)
    (hbB : b ≤ B) {F G : ℕ → ZMod b} {m : Mem} (s : Mem)
    (hf : HoldsSorted n 0 F m) (hg : HoldsSorted n 1 G m) :
    ∃ w, Cmd.Runs m (push s n) B (10000*(n.sqrt+1)) w unpack ∧
      Holds n 0 F w ∧ Holds n 1 G w := by
  have h0 := receive_run m s (by decide : 0 < 3) hB (sorted_word hbB hf)
  have hg' : HoldsSorted n 1 G (receive n 0 m) := by
    intro i hi
    have ha : base n ≤ addr n 1 i := by unfold addr; omega
    exact (receive_ge (by decide : 0 < 3) ha m).trans (hg i hi)
  have h1 := receive_run (receive n 0 m) s (by decide : 1 < 3) hB (sorted_word hbB hg')
  have hh := Cmd.save_ok (root_ok m s (root_room hB))
    (Cmd.save_ok (count_ok m s hB) (Cmd.seq_ok h0 h1))
  have ht : 14*n.sqrt+15 + (1+(12+(1+((3+slots n*205)+(3+slots n*205))))) ≤
      10000*(n.sqrt+1) := by have := slots_le n; omega
  exact ⟨receive n 1 (receive n 0 m), hh.mono ht,
    receive_other (by decide : 1 < 3) (by decide : 0 < 3) (by decide : (0:ℕ) ≠ 1)
      (receive_holds hf), receive_holds hg'⟩

theorem pack_ok {b n B : ℕ} [NeZero b] (_hb : 2 ≤ b) (hB : (n+2)^10 ≤ B)
    (hbB : b ≤ B) {V : ℕ → ZMod b} {m : Mem} (s : Mem) (hv : Holds n 2 V m) :
    ∃ w, Cmd.Runs m (push s n) B (10000*(n.sqrt+1)) w pack ∧ HoldsSorted n 2 V w := by
  have h0 := send_run m s (by decide : 2 < 3) hB (old_word hbB hv)
  have hh := Cmd.save_ok (root_ok m s (root_room hB)) (Cmd.save_ok (count_ok m s hB) h0)
  have ht : 14*n.sqrt+15 + (1+(12+(1+(3+slots n*205)))) ≤ 10000*(n.sqrt+1) := by
    have := slots_le n
    omega
  exact ⟨send n 2 m,hh.mono ht,send_sorted hv⟩

end BSV2.RAM.Ascending
