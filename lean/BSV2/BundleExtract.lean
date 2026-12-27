import BSV2.BundleFirst

/-! Read the uncumulated outer coefficient directly from the exact
product. The register file is shared with sendRows. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle Expr ArithmeticFunction
open BSV2.Bundle renaming limit → packetLimit
variable {n b v D p B a o r : ℕ} {m : Mem} {F G : ℕ → ZMod b}

def lastLow := op .sub (reg 10) (lit 1)
def offsetE := op .add (op .mul (reg 6) lastLow) (query true lastLow (reg 1))
def singleE := save (lit 0)
  (op .mod (op .shr resultE (op .mul (reg 8) offsetE)) (op .shl (lit 1) (reg 8)))

def singleTime (n : ℕ) := 77+2*pickTime n

theorem offset_ok (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (s : Mem) (a o r : ℕ) :
    Runs m (sheetAt s n v D p a o r 0) B (14+pickTime n)
      (slot n (front n v) (front n v)) offsetE := by
  let z := sheetAt s n v D p a o r 0
  have hh := h.n_le
  have hd := h.page
  have hs := h.params.2.1
  have hr := (h.reg.length_bound n).2.2
  have ht := single_bound h.large h.reg.toOrdinary
  have hv := h.large.slots_le.trans h.cap_bound.2.1
  have D' := slot_ok m 1 (s:=z) (x:=D) rfl (by omega : D≤B)
  have L := slot_ok m 10 (s:=z) (x:=mult n v) rfl (by omega : mult n v≤B)
  have A := sub_ok L (lit_ok _ _ (by omega : 1≤B))
  have M := slot_ok m 6 (s:=z) (x:=step n) rfl (by omega : step n≤B)
  have Q := query_ok (h.asPage hp) h.reg.budget true A D'
  simp only [↓reduceIte] at Q
  rw [← single_address h.reg.toOrdinary] at ht ⊢
  exact (add_ok (mul_ok M A (by omega)) Q (by omega)).mono (by unfold pickTime; omega)

theorem single_ok [NeZero b] (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (hs : haveRows n v o F G m) (ho : o+2*rows n v ≤ B)
    (hf : Prefix.reducer n b r m) (hr : r+packetLimit n ≤ B) (s : Mem) (a : ℕ) :
    Runs m (sheet s n v D p a o r) B (singleTime n) (dirMul F G v).val singleE := by
  let z := sheetAt s n v D p a o r 0
  have hh := h.n_le
  have hl := h.params.1
  have hu := h.large.base_le.trans h.params.2.2.2
  have hw := h.large.packed
  have he := h.cap_bound.2.1
  have hi := Nat.mul_le_mul_left (bits n) (single_bound h.large h.reg.toOrdinary).le
  have T := slot_ok m 8 (s:=z) (x:=bits n) rfl (by omega : bits n≤B)
  have A := offset_ok h hp s a o r
  have R := result_ok h hp (h.reg.length_bound n).1 hs ho hf hr s a
  have X := right_ok R (mul_ok T A (by omega))
  have L := exp_ok T (hu.trans (by omega))
  have E := mod_ok X L (base_pos n)
  rw [Nat.shiftRight_eq_div_pow,pow_mul] at E
  rw [← single_digit h.large h.reg.toOrdinary F G]
  exact (save_ok (lit_ok _ _ (Nat.zero_le _)) E).mono (by unfold singleTime; omega)

end BSV2.RAM.Packets
