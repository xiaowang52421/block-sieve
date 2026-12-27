import BSV2.LunaSpaceRationalRange

/-! Integer intermediates of the balanced selector fit in a fixed polynomial word. -/
namespace BSV2.RAM.AtResolution
open Cost

theorem balanced_words {a d : ℕ} (hd : 0<d) (ha : a≤d) (n : ℕ) :
    let B := (n+2)^(d+2)
    H n ≤ B ∧ ell n ≤ B ∧ a ≤ B ∧ d ≤ B ∧
    Nat.log 2 (H n)*a ≤ B ∧ shift n a d ≤ B ∧ groupSize n a d ≤ B ∧
    n.sqrt+groupSize n a d ≤ B ∧ balanced n a d ≤ B ∧
    groupSize n a d*balanced n a d ≤ B := by
  have hH : H n ≤ n+1 := by
    have hh := (Nat.log_le_self 2 n.sqrt).trans (Nat.sqrt_le_self n)
    unfold H
    omega
  have he : ell n ≤ n+2 := by
    have hh : Nat.clog 2 (H n) ≤ H n :=
      (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 Nat.lt_two_pow_self.le
    unfold ell
    omega
  have hl := (Nat.log_le_self 2 (H n)).trans hH
  have hsh : shift n a d ≤ n+1 := by
    unfold shift
    apply le_trans _ hl
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm d]; exact Nat.mul_le_mul_left _ ha)
  have hg : groupSize n a d ≤ n+1 := (group_le_height n hd ha).trans hH
  have hsum : n.sqrt+groupSize n a d ≤ 2*(n+1) := by
    have := Nat.sqrt_le_self n
    omega
  have hprod := (ceil_size n a d).2.trans hsum
  have htwo : 2*(n+1) ≤ (n+2)^(d+2) := by
    exact (show 2*(n+1) ≤ (n+2)^2 by nlinarith).trans
      (Nat.pow_le_pow_right (by omega) (by omega : 2≤d+2))
  have hd' : d+1 ≤ (n+2)^d :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega : 2≤n+2) d)
  have hd'' : d ≤ (n+2)^(d+2) := (by omega : d≤d+1) |>.trans
    (hd'.trans (Nat.pow_le_pow_right (by omega) (by omega : d≤d+2)))
  have hl' : Nat.log 2 (H n)*a ≤ (n+2)^(d+2) := calc
    _ ≤ (n+1)*d := Nat.mul_le_mul hl ha
    _ ≤ (n+2)^2 * (n+2)^d := Nat.mul_le_mul (by nlinarith) (by omega)
    _ = _ := by rw [← pow_add]; congr 1; omega
  have hB : n+2 ≤ (n+2)^(d+2) := by omega
  exact ⟨hH.trans (by omega),he.trans hB,ha.trans hd'',hd'',hl',
    hsh.trans (by omega),hg.trans (by omega),hsum.trans htwo,
    (balanced_le_sqrt n a d).trans ((Nat.sqrt_le_self n).trans (by omega)),
    hprod.trans htwo⟩

end BSV2.RAM.AtResolution
