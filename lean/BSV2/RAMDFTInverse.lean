import BSV2.RAMDFTForward

/-! Reverse-frequency reads, scaling and overlap addition. -/
namespace BSV2.RAM.DFT
open Expr BSV2.Dyadic
variable {m s : Mem} {X T B N L a u d k r t v : ℕ} {x : ℕ → Ring X} {e f : Expr}

structure Inverse (X k N L T a u B : ℕ) : Prop extends Fit X B where
  positive : 0 < L
  order : N = 2^k
  size : T = N*L
  destination : u+T ≤ a
  data : a+2*T ≤ B

theorem Inverse.bounds (h : Inverse X k N L T a u B) :
    0 < N ∧ N ≤ B ∧ 2*L ≤ B ∧ k ≤ B ∧ T ≤ B := by
  have hp : 0 < N := by rw [h.order]; positivity
  have hn := Nat.le_mul_of_pos_right N h.positive
  have hl := Nat.le_mul_of_pos_left L hp
  have ht := h.data
  have hk := (Nat.lt_two_pow_self (n:=k)).trans_eq h.order.symm
  rw [← h.size] at hn hl
  omega

def readReverse (e f : Expr) := indexE 8
  (op .add (op .mul (op .mod (op .sub (reg 4) e) (reg 4)) (op .mul (lit 2) (reg 5))) f)

def outer := op .div (reg 0) (reg 5)
def inner := op .mod (reg 0) (reg 5)

def overlap := branch outer
  (readReverse (op .sub outer (lit 1)) (op .add (reg 5) inner)) (lit 0)
def inverseWord := reduce2 .mul (reg 7)
  (phaseWord (reg 7) (op .sub (op .mul (lit 2) (reg 6)) (reg 3)))
  (reduce2 .add (reg 7) (readReverse outer inner) overlap)

theorem reverse_ok (h : Inverse X k N L T a u B) (hn : s 4=N) (hl : s 5=L) (ha : s 8=a)
    (g : ArrayAt m a (2*T) (values x)) (he : Runs m s B t d e)
    (hf : Runs m s B v r f) (hr : r < 2*L) :
    Runs m s B (t+v+13) (x (reverseIndex N (2*L) d r)).val (readReverse e f) := by
  obtain ⟨hp,hN,hL,_,_⟩ := h.bounds
  have P := slot_ok m _ hn hN
  have W := slot_ok m _ hl (by omega : L ≤ B)
  have ht : N*(2*L) = 2*T := by rw [h.size]; ring
  have hi := (reverse_lt (N:=N) hp hr d).trans_eq ht
  have hb := h.data
  have bit := mod_ok (sub_ok P he) P hp
  have dbl := mul_ok (lit_ok _ _ h.two) W hL
  have hu := hi
  unfold reverseIndex at hu
  have H := add_ok (mul_ok bit dbl (by omega)) hf (by omega)
  exact (index_ok hb ha g H hi (val_fits h.arithmetic _)).mono (by omega)

theorem inverseWord_ok {i : ℕ} (h : Inverse X k N L T a u B) (hi : i<T)
    (hi' : s 0=i) (hk : s 3=k) (hn : s 4=N) (hl : s 5=L) (hx : s 6=X)
    (hb : s 7=modulus X) (ha : s 8=a) (g : ArrayAt m a (2*T) (values x)) :
    Runs m s B 63 (unpack N L k x i).val inverseWord := by
  obtain ⟨_,_,hL,hK,hT⟩ := h.bounds
  have hX := h.period
  have V := slot_ok m _ hb h.arithmetic.base
  have R := slot_ok m _ hi' (hi.le.trans hT)
  have D := slot_ok m _ hl (by omega : L ≤ B)
  have P := slot_ok m _ hx (by omega : X ≤ B)
  have H := slot_ok m _ hk hK
  have I := div_ok R D h.positive
  have J := mod_ok R D h.positive
  have U := sub_ok (mul_ok (lit_ok _ _ h.two) P hX) H
  have S := phaseWord_ok h.toFit V U (Nat.sub_le _ _)
  have hr := Nat.mod_lt i h.positive
  have Y := reverse_ok h hn hl ha g I J (by omega)
  have Z : Runs m s B 28
      (if 0 < i/L then x (reverseIndex N (2*L) (i/L-1) (L+i%L)) else 0).val overlap := by
    by_cases he : 0 < i/L
    · rw [ite_eq_left he]
      have I' := sub_ok I (lit_ok _ _ (le_trans (by decide : 1 ≤ 2) h.two))
      have J' := add_ok D J (by omega)
      exact yes_ok I he.ne' (reverse_ok h hn hl ha g I' J' (by omega)) _
    · rw [ite_eq_right he,ZMod.val_zero]
      rw [Nat.eq_zero_of_not_pos he] at I
      exact (no_ok I (readReverse (op .sub outer (lit 1)) (op .add (reg 5) inner))
        (lit_ok _ _ (Nat.zero_le _))).mono (by omega)
  exact dynamic_mul h.arithmetic V S (dynamic_add h.arithmetic V Y Z)

end BSV2.RAM.DFT
