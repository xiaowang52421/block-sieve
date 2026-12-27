import BSV2.LunaReachQuotientOrder

/-! The external tables use separate contiguous increasing-order regions. -/
namespace BSV2.RAM.Ascending

def base (n : ℕ) := 6*n.sqrt+3
def addr (n ch i : ℕ) := base n + ch * slots n + (i-1)

def HoldsSorted {b : ℕ} (n ch : ℕ) (F : ℕ → ZMod b) (m : Mem) :=
  ∀ i ∈ initial (slots n), m (addr n ch i) = (F (entry n (sortedSlot n i))).val

theorem addr_lt {n ch i : ℕ} (hc : ch < 3) (hi : i ∈ initial (slots n)) :
    addr n ch i < (n+2)^6 := by
  have hi0 := (mem_initial.mp hi).1
  have hi' := (mem_initial.mp hi).2
  have hs := slots_le n
  have hh : ch * slots n ≤ 2 * (2*n.sqrt) :=
    Nat.mul_le_mul (by omega) hs
  have hn := Nat.sqrt_le_self n
  have hb : addr n ch i ≤ 12*n.sqrt+2 := by
    unfold addr base
    omega
  have hp : 3 ≤ (n+2)^4 :=
    (by decide : 3 ≤ 2^4) |>.trans (Nat.pow_le_pow_left (by omega) _)
  calc
    addr n ch i ≤ 12*n.sqrt+2 := hb
    _ < 12*n+3 := by omega
    _ ≤ (n+2)^2 * 3 := by nlinarith
    _ ≤ (n+2)^2 * (n+2)^4 := Nat.mul_le_mul_left _ hp
    _ = (n+2)^6 := by ring

private theorem addr_channel {n ch i : ℕ} (hi : i ∈ initial (slots n)) :
    (addr n ch i - base n) / slots n = ch := by
  obtain ⟨hp,hl⟩ := mem_initial.mp hi
  unfold addr
  rw [show base n + ch * slots n + (i-1) - base n = ch * slots n + (i-1) by omega]
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

theorem addr_inj {n ch ch' i i' : ℕ}
    (hi : i ∈ initial (slots n)) (hi' : i' ∈ initial (slots n))
    (h : addr n ch i = addr n ch' i') : ch = ch' ∧ i = i' := by
  have he := congrArg (fun x => (x-base n) / slots n) h
  rw [addr_channel hi, addr_channel hi'] at he
  subst ch'
  have hp := (mem_initial.mp hi).1
  have hp' := (mem_initial.mp hi').1
  unfold addr at h
  exact ⟨rfl,by omega⟩

end BSV2.RAM.Ascending
