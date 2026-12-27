import BSV2.LunaReachAscendingBase
import BSV2.RAMNat
import BSV2.RAMRules

/-! Address expressions for the two representations. -/
namespace BSV2.RAM.Ascending
open BSV2.RAM.Expr

private theorem linear_room {n B : ℕ} (h : (n+2)^10 ≤ B) : 20*n+20 ≤ B := by
  calc
    _ ≤ (n+2)^2*5 := by nlinarith
    _ ≤ (n+2)^2*(n+2)^8 := Nat.mul_le_mul_left _ ((by decide : 5 ≤ 2^8).trans
      (Nat.pow_le_pow_left (by omega) _))
    _ = (n+2)^10 := by ring
    _ ≤ B := h

def countE : Expr := .op .add (.reg 0) (.op .div (.reg 1) (.op .add (.reg 0) (.lit 1)))

def slotE : Expr :=
  .branch (.op .lt (.reg 2) (.op .add (.reg 0) (.lit 1)))
    (.op .sub (.op .add (.reg 2) (.reg 1)) (.reg 0)) (.op .add (.reg 0) (.lit 1))

def oldE (ch : ℕ) : Expr := .op .add (.op .mul (.lit 3) slotE) (.lit ch)

def extE (ch : ℕ) : Expr :=
  .op .add (.op .add (.op .add (.op .mul (.lit 6) (.reg 2)) (.lit 3))
    (.op .mul (.lit ch) (.reg 1))) (.reg 0)

theorem count_ok (m s : Mem) {n B : ℕ} (hB : (n+2)^10 ≤ B) :
    Runs m (push (push s n) n.sqrt) B 12 (slots n) countE := by
  have hr := linear_room hB
  have a : Runs m (push (push s n) n.sqrt) B 1 n.sqrt (.reg 0) :=
    reg_ok m 0 (show (push (push s n) n.sqrt) 0 ≤ B by
      change n.sqrt ≤ B
      have := Nat.sqrt_le_self n
      omega)
  have b : Runs m (push (push s n) n.sqrt) B 1 n (.reg 1) :=
    reg_ok m 1 (show (push (push s n) n.sqrt) 1 ≤ B by change n ≤ B; omega)
  have c := op_ok .add a (lit_ok m _ (show 1 ≤ B by omega))
    (show n.sqrt+1 ≤ B by have := Nat.sqrt_le_self n; omega)
  have d := op_ok .div b c ((Nat.div_le_self ..).trans (show n ≤ B by omega))
    (by simp [Op.legal,Op.run])
  have e := op_ok .add a d
    (show n.sqrt + n / (n.sqrt+1) ≤ B by have := Nat.sqrt_le_self n
                                         have := slots_le n
                                         unfold slots at this
                                         omega)
  exact e.mono (by decide)

theorem slot_ok (m s : Mem) {n B i : ℕ} (hi : i < slots n) (hB : (n+2)^10 ≤ B)
    (h0 : s 0 = i) (h1 : s 1 = slots n) (h2 : s 2 = n.sqrt) :
    Runs m s B 40 (sortedSlot n (i+1)) slotE := by
  have hr := linear_room hB
  have hs := slots_le n
  have hn := Nat.sqrt_le_self n
  have a : Runs m s B 1 i (.reg 0) := by simpa only [h0] using (reg_ok m 0 (show s 0 ≤ B by rw [h0]; omega))
  have b : Runs m s B 1 (slots n) (.reg 1) := by
    simpa only [h1] using (reg_ok m 1 (show s 1 ≤ B by rw [h1]; omega))
  have c : Runs m s B 1 n.sqrt (.reg 2) := by
    simpa only [h2] using (reg_ok m 2 (show s 2 ≤ B by rw [h2]; omega))
  have d := op_ok .add a (lit_ok m s (show 1 ≤ B by omega)) (show i+1 ≤ B by omega)
  have e := lt_ok c d (show 1 ≤ B by omega)
  simp only [Op.run] at e
  unfold slotE sortedSlot
  by_cases h : n.sqrt < i+1
  · simp only [h,ite_true] at e ⊢
    have f := op_ok .add c b (show n.sqrt+slots n ≤ B by omega)
    have g := op_ok .sub f a ((Nat.sub_le ..).trans (show n.sqrt+slots n ≤ B by omega))
    have g' : Runs m s B 6 (n.sqrt + slots n + 1 - (i+1))
        (.op .sub (.op .add (.reg 2) (.reg 1)) (.reg 0)) := by
      simpa only [Op.run,Op.time,show n.sqrt + slots n + 1 - (i+1) = n.sqrt + slots n - i by omega] using g
    exact (yes_ok e (by decide) g' _).mono (by decide)
  · simp only [h,ite_false] at e ⊢
    exact (no_ok e _ d).mono (by decide)

theorem old_ok (m s : Mem) {n B i ch : ℕ} (hi : i < slots n) (hc : ch < 3)
    (hB : (n+2)^10 ≤ B) (h0 : s 0 = i) (h1 : s 1 = slots n) (h2 : s 2 = n.sqrt) :
    Runs m s B 100 (cell ch (sortedSlot n (i+1))) (oldE ch) := by
  have hr := linear_room hB
  have hn := Nat.sqrt_le_self n
  have hs : sortedSlot n (i+1) ≤ 2*n :=
    ((mem_initial.mp (sortedSlot_mem (mem_initial.mpr ⟨by omega,by omega⟩))).2.trans
      (slots_le n)).trans (Nat.mul_le_mul_left _ hn)
  have a := slot_ok m s hi hB h0 h1 h2
  have b := op_ok .mul (lit_ok m s (show 3 ≤ B by omega)) a
    (show 3 * sortedSlot n (i+1) ≤ B by omega)
  have c := op_ok .add b (lit_ok m s (show ch ≤ B by omega))
    (show 3*sortedSlot n (i+1)+ch ≤ B by omega)
  exact c.mono (by decide)

theorem ext_ok (m s : Mem) {n B i ch : ℕ} (hi : i < slots n) (hc : ch < 3)
    (hB : (n+2)^10 ≤ B) (h0 : s 0 = i) (h1 : s 1 = slots n) (h2 : s 2 = n.sqrt) :
    Runs m s B 100 (addr n ch (i+1)) (extE ch) := by
  have hr := linear_room hB
  have hn := Nat.sqrt_le_self n
  have hs := slots_le n
  have hh : ch*slots n ≤ 4*n := (Nat.mul_le_mul (by omega : ch ≤ 2) hs).trans
    (by omega : 2*(2*n.sqrt) ≤ 4*n)
  have a : Runs m s B 1 i (.reg 0) := by
    simpa only [h0] using (reg_ok m 0 (show s 0 ≤ B by rw [h0]; omega))
  have b : Runs m s B 1 (slots n) (.reg 1) := by
    simpa only [h1] using (reg_ok m 1 (show s 1 ≤ B by rw [h1]; omega))
  have c : Runs m s B 1 n.sqrt (.reg 2) := by
    simpa only [h2] using (reg_ok m 2 (show s 2 ≤ B by rw [h2]; omega))
  have d := op_ok .mul (lit_ok m s (show 6 ≤ B by omega)) c
    (show 6*n.sqrt ≤ B by omega)
  have e := op_ok .add d (lit_ok m s (show 3 ≤ B by omega))
    (show 6*n.sqrt+3 ≤ B by omega)
  have f := op_ok .mul (lit_ok m s (show ch ≤ B by omega)) b
    (show ch*slots n ≤ B by omega)
  have g := op_ok .add e f (show 6*n.sqrt+3+ch*slots n ≤ B by omega)
  have h := op_ok .add g a (show 6*n.sqrt+3+ch*slots n+i ≤ B by omega)
  simpa only [extE,addr,base,Op.run,Nat.add_sub_cancel] using (h.mono (by decide : _ ≤ 100))

end BSV2.RAM.Ascending
