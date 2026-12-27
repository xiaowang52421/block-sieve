import BSV2.BundleStored

/-! The guarded shift skips exactly the contributions divisible by the
word cutoff. Large unused displacements are never exponentiated. -/
namespace BSV2.RAM.Prefix
open Expr BSV2.Bundle
open BSV2.Bundle renaming limit → packetLimit, slots → packetSlots
variable {n b d a f v i B : ℕ} {m s : Mem} {F : ℕ → ZMod b}

def shifted := branch (op .lt (op .mul powerE jumpE) (reg 13))
    (op .shl (load upperLoc) (op .mul (reg 12) (op .mul powerE jumpE))) (lit 0)
def combine := op .mod (op .add (load lowerLoc) shifted) (reg 14)
def buildCell : Cmd := .store thisLoc (branch (reg 0) combine (indexE 10 (reg 4)))

def amount (n v i : ℕ) (F : ℕ → ZMod b) :=
  if offset n v i < packetSlots n then
    stored n F v i * base n ^ offset n v i else 0

theorem Space.square (h : Space n b d a f B) : n+n*n ≤ B := by
  have hx := (Nat.le_add_left (capacity n) a).trans h.area
  unfold capacity at hx
  nlinarith

theorem amount_le (h : Space n b d a f B) (F : ℕ → ZMod b) (v i : ℕ) :
    amount n v i F ≤ n*n := by
  unfold amount
  split
  · next he =>
    exact Nat.mul_le_mul ((stored_lt n F v i).le.trans h.params.1)
      ((Nat.pow_le_pow_right (base_pos n) he.le).trans h.params.1)
  · exact Nat.zero_le _

namespace Cursor
variable (h : Cursor n b d a f v (i+1) B m s)
include h

theorem shifted_ok (hu : m (location a n v i)=stored n F v i) :
    Runs m s B 75 (amount n v i F) shifted := by
  obtain ⟨hl,_,hc,ht,_⟩ := h.room.params
  have hn := h.room.low
  have C := slot_ok m _ h.count (by omega : packetSlots n ≤ B)
  have L := slot_ok m _ h.length (by omega : bits n ≤ B)
  have D := lt_ok h.shift C h.one
  have hv := (stored_lt n F v i).le.trans hl
  have A := read_ok h.upper hu (by omega)
  unfold shifted amount
  by_cases hw : offset n v i < packetSlots n
  · rw [ite_eq_left hw] at D ⊢
    have P := mul_ok L h.shift (h.room.multiply ht (hw.le.trans hc))
    have he := amount_le h.room F v i
    rw [amount,ite_eq_left hw,base,← pow_mul,← Nat.shiftLeft_eq] at he
    have J := left_ok A P (he.trans (h.room.multiply le_rfl le_rfl))
    rw [Nat.shiftLeft_eq,pow_mul] at J
    exact yes_ok D one_ne_zero J _
  · rw [ite_eq_right hw] at D ⊢
    exact (no_ok D _ (lit_ok _ _ (Nat.zero_le _))).mono (by omega)

theorem combine_ok (hu : m (location a n v i)=stored n F v i)
    (hl : m (location a n (lower v i) (down v i)) = stored n F (lower v i) (down v i)) :
    Runs m s B 113 (stored n F v (i+1)) combine := by
  have hh := h.room.params.1
  have hn := h.room.low
  have hs := h.room.square
  have hx := amount_le h.room F v i
  have hy := (stored_lt n F (lower v i) (down v i)).le.trans hh
  have X := h.shifted_ok hu
  have Y := read_ok h.lowerRun hl (by omega)
  have U := slot_ok m _ h.bound (by omega : packetLimit n ≤ B)
  rw [stored_step n F h.good.pos h.good.2]
  exact mod_ok (add_ok Y X (by omega)) U (limit_pos n)

end Cursor
end BSV2.RAM.Prefix
