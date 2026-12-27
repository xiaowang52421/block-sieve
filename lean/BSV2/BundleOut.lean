import BSV2.BundleArgs

/-! Complementary row selection, overlap of adjacent natural products,
digit-wise reduction, and the final degree shift. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle Expr ArithmeticFunction
open BSV2.Bundle renaming limit → packetLimit
variable {n b v D p B a o r k : ℕ} {m : Mem} {F G : ℕ → ZMod b}

def rawRows (n v : ℕ) (F G : ℕ → ZMod b) :=
  productRows n v (front n v) F G
def haveRows (n v o : ℕ) (F G : ℕ → ZMod b) (m : Mem) :=
  ArrayAt m o (2*rows n v) (rawRows n v F G)

def resultE :=
  op .shr (trimRead (reg 15) (overlapWord (reg 14) compE (reg 11)))
    (op .mul (reg 8) (tailE true compE))

theorem result_ok [NeZero b] (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (hk : k<rootCount n v) (hs : haveRows n v o F G m) (ho : o+2*rows n v ≤ B)
    (hf : Prefix.reducer n b r m) (hr : r+packetLimit n ≤ B) (s : Mem) (a : ℕ) :
    Runs m (sheetAt s n v D p a o r k) B (54+pickTime n) (out n v F G k) resultE := by
  let z := sheetAt s n v D p a o r k
  have hd := h.n_le
  obtain ⟨hb,_,hj,hl⟩ := h.params
  have R := slot_ok m 15 (s:=z) (x:=r) rfl (by omega : r≤B)
  have O := slot_ok m 14 (s:=z) (x:=o) rfl (by omega : o≤B)
  have Y := slot_ok m 11 (s:=z) (x:=rowBase n v) rfl (by omega : rowBase n v≤B)
  have S := slot_ok m 8 (s:=z) (x:=bits n) rfl (by omega : bits n≤B)
  have E := comp_ok (s:=z) h hk m rfl rfl
  have hj' := complement_lt hk
  have D' := tail_ok h hp true rfl rfl E hj'
  have U := (forward_sound h.large h.reg.toOrdinary hj').space
  have hh := h.large.slots_le.trans h.cap_bound.2.1
  have hw : bits n*cardFactors (root n v (complement n v k)) ≤ B := by
    have hh' : cardFactors (root n v (complement n v k)) ≤ 3*n := by
      dsimp only [forwardNode] at U; omega
    apply le_trans (Nat.mul_le_mul hb hh')
    exact (show n*(3*n) ≤ (n+2)^6 from
      (show n*(3*n) ≤ (n+2)^3 by nlinarith [Nat.zero_le (n^3)]).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 3≤6))).trans h.word
  have T := mul_ok S D' hw
  have hlt := h.reg.rows_bound.2.1
  have hs' : base n^(2*span n (front n v)) ≤ B :=
    (h.large.packed_square (span_le (front_fit h.large v))).trans
      ((Nat.le_succ _).trans (h.large.arithmetic h.word).2.base)
  have H : Radix.Light (base n) (safe n) v.divisors (weights F) (weights G) :=
    h.large.light h.reg.count F G
  have W := span_pos n (front_cut n h.reg.pos).left
  have Z := overlap_ok H W hs' ho (e:=slot n v) hs O E Y (by omega)
  have X := trim_read H.base hr hf R Z ((H.overlap_lt W _ _).trans_le hj)
  have P := right_ok X T
  simp only [↓reduceIte,Nat.shiftRight_eq_div_pow,pow_mul] at P
  rw [out_eq h.reg.toOrdinary hk]
  exact P.mono (by omega)

end BSV2.RAM.Packets
