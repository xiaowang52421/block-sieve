import BSV2.RAMDyadic

/-! Single output of a Stockham pass, with both reads and the full
computation of the power of two charged to that output. -/
namespace BSV2.RAM.DFT
open Expr BSV2.Dyadic
variable {m s : Mem} {X M A B a i : ℕ} {x : ℕ → Ring X}

def leftIndex := op .add
  (op .mul (op .mod (op .div (reg 0) (reg 5)) (reg 4)) (op .mul (lit 2) (reg 5)))
  (op .mod (reg 0) (reg 5))

def exponent := op .mul
  (op .div (op .mul (lit 2) (reg 6)) (op .mul (lit 2) (reg 4))) (op .div (reg 0) (reg 5))

def butterflyWord := reduce2 .add (reg 7) (indexE 3 leftIndex)
    (reduce2 .mul (reg 7) (phaseWord (reg 7) exponent) (indexE 3 (op .add leftIndex (reg 5))))

structure Cell (X M A a i B : ℕ) (s : Mem) : Prop extends Fit X B where
  length : 0 < M
  stride : 0 < A
  divides : 2*M ∣ 2*X
  range : i < 2*M*A
  space : a+2*M*A ≤ B
  index : s 0 = i
  start : s 3 = a
  size : s 4 = M
  pitch : s 5 = A
  bits : s 6 = X
  ring : s 7 = modulus X

theorem Cell.registers (h : Cell X M A a i B s) :
    2*M ≤ B ∧ 2*A ≤ B := by
  have hm := Nat.le_mul_of_pos_right (2*M) h.stride
  have ha := Nat.le_mul_of_pos_left (2*A) h.length
  rw [show M*(2*A) = 2*M*A by ring] at ha
  have := h.space
  omega

theorem leftIndex_ok (m : Mem) (h : Cell X M A a i B s) :
    Runs m s B 13 (first M A i) leftIndex := by
  obtain ⟨hm,ha⟩ := h.registers
  have hb := h.space
  have hi := h.range
  have R := slot_ok m _ h.index (by omega : i ≤ B)
  have P := slot_ok m _ h.pitch (by omega : A ≤ B)
  have W := slot_ok m _ h.size (by omega : M ≤ B)
  have T := mul_ok (lit_ok _ _ h.two) P ha
  have g := first_lt h.length h.stride i
  unfold first at g
  exact add_ok (mul_ok (mod_ok (div_ok R P h.stride) W h.length) T (by omega))
    (mod_ok R P h.stride) (by omega)

theorem exponent_ok (m : Mem) (h : Cell X M A a i B s) :
    Runs m s B 11 (twist X M A i) exponent := by
  obtain ⟨hm,ha⟩ := h.registers
  have hb := h.space
  have hi := h.range
  have hx := h.period
  have R := slot_ok m _ h.index (by omega : i ≤ B)
  have P := slot_ok m _ h.pitch (by omega : A ≤ B)
  have W := slot_ok m _ h.size (by omega : M ≤ B)
  have T := slot_ok m _ h.bits (by omega : X ≤ B)
  have e := div_ok (mul_ok (lit_ok _ _ h.two) T hx) (mul_ok (lit_ok _ _ h.two) W hm)
    (Nat.mul_pos (by decide) h.length)
  exact mul_ok e (div_ok R P h.stride) ((twist_lt h.pos h.stride h.divides hi).le.trans hx)

theorem butterflyWord_ok (h : Cell X M A a i B s)
    (f : ArrayAt m a (2*M*A) (values (layer X M (2*A) x))) :
    Runs m s B 55 (layer X (2*M) A x i).val butterflyWord := by
  have hl := first_lt h.length h.stride i
  have P := slot_ok m _ h.pitch ((show A ≤ 2*A by omega).trans h.registers.2)
  have V := slot_ok m _ h.ring h.arithmetic.base
  have R := leftIndex_ok m h
  have B₀ := h.space
  have u := index_ok h.space h.start f R (by omega) (val_fits h.arithmetic _)
  have v := index_ok h.space h.start f (add_ok R P (by omega)) hl (val_fits h.arithmetic _)
  have z := phaseWord_ok h.toFit V (exponent_ok m h) (twist_lt h.pos h.stride h.divides h.range).le
  rw [layer_step x h.length h.stride h.divides]
  exact dynamic_add h.arithmetic V u (dynamic_mul h.arithmetic V z v)

end BSV2.RAM.DFT
