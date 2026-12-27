import BSV2.LunaReachAscendingCopy

/-! One-channel transfers between contiguous and interleaved quotient tables. -/
namespace BSV2.RAM.Ascending

def outside (n ch i : ℕ) := addr n ch (i+1)
def inside (n ch i : ℕ) := cell ch (sortedSlot n (i+1))
def receive (n ch : ℕ) (m : Mem) := sweep m (outside n ch) (inside n ch) (slots n)
def send (n ch : ℕ) (m : Mem) := sweep m (inside n ch) (outside n ch) (slots n)

theorem inside_lt {n ch i : ℕ} (hc : ch < 3) (hi : i < slots n) :
    inside n ch i < base n := by
  have hi' : i+1 ∈ initial (slots n) := mem_initial.mpr ⟨by omega,by omega⟩
  have hs := (mem_initial.mp (sortedSlot_mem hi')).2
  have ht := slots_le n
  unfold inside cell base
  omega

theorem outside_ge (n ch i : ℕ) : base n ≤ outside n ch i := by
  unfold outside addr
  omega

theorem inside_inj {n ch i j : ℕ} (hi : i < slots n) (hj : j < slots n)
    (h : inside n ch i = inside n ch j) : i = j := by
  have hi' : i+1 ∈ initial (slots n) := mem_initial.mpr ⟨by omega,by omega⟩
  have hj' : j+1 ∈ initial (slots n) := mem_initial.mpr ⟨by omega,by omega⟩
  have he : sortedSlot n (i+1) = sortedSlot n (j+1) := by
    unfold inside cell at h
    omega
  have he' := congrArg (sortedSlot n) he
  rw [sortedSlot_involutive hi',sortedSlot_involutive hj'] at he'
  omega

theorem outside_inj {n ch i j : ℕ} (hi : i < slots n) (hj : j < slots n)
    (h : outside n ch i = outside n ch j) : i = j := by
  have he := (addr_inj (mem_initial.mpr ⟨by omega,by omega⟩)
    (mem_initial.mpr ⟨by omega,by omega⟩) h).2
  omega

theorem receive_ge {n ch a : ℕ} (hc : ch < 3) (ha : base n ≤ a) (m : Mem) :
    receive n ch m a = m a := by
  apply sweep_keep
  intro i hi
  exact ne_of_gt (lt_of_lt_of_le (inside_lt hc hi) ha)

theorem receive_other {b n ch ch' : ℕ} {F : ℕ → ZMod b} {m : Mem}
    (hc : ch < 3) (hc' : ch' < 3) (hne : ch' ≠ ch) (h : Holds n ch' F m) :
    Holds n ch' F (receive n ch m) := by
  intro q hq
  have he : receive n ch m (cell ch' (key n q)) = m (cell ch' (key n q)) := by
    apply sweep_keep
    intro i hi
    exact cell_ne hc' hc hne
  rw [he]
  exact h q hq

theorem receive_value {n ch i : ℕ} (m : Mem) (hi : i < slots n) :
    receive n ch m (inside n ch i) = m (outside n ch i) :=
  sweep_at m _ _ hi (fun _ ha _ hb => inside_inj ha hb)

theorem receive_holds {b n ch : ℕ} {F : ℕ → ZMod b} {m : Mem}
    (h : HoldsSorted n ch F m) : Holds n ch F (receive n ch m) := by
  intro q hq
  let i := sortedSlot n (key n q)
  have hi : i ∈ initial (slots n) := sortedSlot_mem (key_mem hq)
  have hi0 := (mem_initial.mp hi).1
  have hi1 := (mem_initial.mp hi).2
  have he : sortedSlot n i = key n q := sortedSlot_involutive (key_mem hq)
  have hv := receive_value (ch:=ch) m (show i-1 < slots n by omega)
  change receive n ch m (cell ch (sortedSlot n (i-1+1))) = m (addr n ch (i-1+1)) at hv
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i),he] at hv
  rw [hv,h i hi,he,entry_key hq]

theorem send_sorted {b n ch : ℕ} {F : ℕ → ZMod b} {m : Mem}
    (h : Holds n ch F m) : HoldsSorted n ch F (send n ch m) := by
  intro i hi
  have hi0 := (mem_initial.mp hi).1
  have hi1 := (mem_initial.mp hi).2
  have hv : send n ch m (outside n ch (i-1)) = m (inside n ch (i-1)) :=
    sweep_at m _ _ (by omega) (fun _ ha _ hb => outside_inj ha hb)
  change send n ch m (addr n ch (i-1+1)) =
    m (cell ch (sortedSlot n (i-1+1))) at hv
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hv
  rw [hv]
  have hm := sortedSlot_mem hi
  have hh := h _ (entry_mem hm)
  rw [key_entry hm] at hh
  exact hh

private theorem slots_room {n B : ℕ} (h : (n+2)^10 ≤ B) : slots n ≤ B := by
  have hp := (Nat.pow_le_pow_right (by omega : 0 < n+2) (by decide : 2 ≤ 10)).trans h
  have hn := Nat.sqrt_le_self n
  have hs := slots_le n
  nlinarith

def stack (s : Mem) (n : ℕ) := push (push (push s n) n.sqrt) (slots n)

theorem receive_run (m s : Mem) {n B ch : ℕ} (hc : ch < 3) (hB : (n+2)^10 ≤ B)
    (hv : ∀ i < slots n, m (outside n ch i) ≤ B) :
    Cmd.Runs m (stack s n) B (3+slots n*205) (receive n ch m)
      (copyLoop (extE ch) (oldE ch)) := by
  apply copyLoop_ok m (stack s n) (src:=outside n ch) (dst:=inside n ch)
    (by rfl) (slots_room hB)
  · intro m' i hi
    exact ext_ok m' _ hi hc hB rfl rfl rfl
  · intro m' i hi
    exact old_ok m' _ hi hc hB rfl rfl rfl
  · exact hv
  · intro i hi j _
    exact ne_of_lt ((inside_lt hc hi).trans_le (outside_ge n ch j))

theorem send_run (m s : Mem) {n B ch : ℕ} (hc : ch < 3) (hB : (n+2)^10 ≤ B)
    (hv : ∀ i < slots n, m (inside n ch i) ≤ B) :
    Cmd.Runs m (stack s n) B (3+slots n*205) (send n ch m)
      (copyLoop (oldE ch) (extE ch)) := by
  apply copyLoop_ok m (stack s n) (src:=inside n ch) (dst:=outside n ch)
    (by rfl) (slots_room hB)
  · intro m' i hi
    exact old_ok m' _ hi hc hB rfl rfl rfl
  · intro m' i hi
    exact ext_ok m' _ hi hc hB rfl rfl rfl
  · exact hv
  · intro i _ j hj
    exact ne_of_gt ((inside_lt hc hj).trans_le (outside_ge n ch i))

end BSV2.RAM.Ascending
