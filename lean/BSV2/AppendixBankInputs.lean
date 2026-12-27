import BSV2.AppendixBankPeak

/-! Runtime computation of the common width cap, table stride and
component address. A caller supplies only S, ell and the memory base. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n N : ℕ} {A : Machines b}
  {s m w : Mem} {q : Part b}
open Expr
variable {S u h : ℕ}

def square (e : Expr) := op .mul e e

def padExpr (e : Expr) := op .shl (lit 1) (square (square (square e)))

def limitExpr (V W : Expr) := op .div W (padExpr V)

def sizeExpr (V U : Expr) := op .mul (op .add U (lit 1)) (spaceExpr V U)

def slotExpr (T P : Expr) (q : Part b) := op .add T (op .mul (lit q.val) P)

theorem square_ok {e : Expr} (he : Runs m s B d u e) (hb : u^2 ≤ B) :
    Runs m s B (d+(d+1)) (u^2) (square e) := by
  rw [sq] at *
  exact mul_ok he he hb

theorem pad_ok {e : Expr} (he : Runs m s B d v e) (hb : 2^(v^8) ≤ B) :
    Runs m s B (8*d+9) (2^(v^8)) (padExpr e) := by
  have hh : v^8 ≤ B := Nat.lt_two_pow_self.le.trans hb
  have ht : 1 ≤ B := Nat.one_le_two_pow.trans hb
  have h4 : v^4 ≤ B := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (v^4)).trans
    (by rwa [← pow_mul])
  have h2 : v^2 ≤ B := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (v^2)).trans
    (by rwa [← pow_mul])
  have h := square_ok (square_ok (square_ok he h2)
    (show (v^2)^2 ≤ B by rw [← pow_mul];exact h4))
    (show ((v^2)^2)^2 ≤ B by rw [← pow_mul,← pow_mul];exact hh)
  have ho := op_ok .shl (lit_ok _ _ ht) h (by
    rw [Op.run,Nat.shiftLeft_eq,one_mul,← pow_mul,← pow_mul];exact hb)
  rw [Op.run,Nat.shiftLeft_eq,one_mul,← pow_mul,← pow_mul] at ho
  exact ho.mono (by simp only [Op.time];omega)

theorem limit_ok {V W : Expr} (hv : Runs m s B 1 v V) (hs : Runs m s B 1 S W)
    (hb : 2^(v^8) ≤ B) : Runs m s B 19 (limit v S) (limitExpr V W) :=
  div_ok hs (pad_ok hv hb) (by positivity)

theorem size_ok {V U : Expr} (hv : Runs m s B 1 v V) (hk : Runs m s B 1 K U)
    (hb : size v K ≤ B) : Runs m s B 31 (size v K) (sizeExpr V U) := by
  have hp := (room_size v K).2.2
  exact mul_ok (add_ok hk (lit_ok _ _ (by omega : 1≤B)) (by omega))
    (spaceExpr_ok hv hk ((room_size v K).1.trans hb)) hb

def slot (t v K : ℕ) (q : Part b) := t+q.val*size v K

def extent (b v K : ℕ) := (b+1)*size v K

theorem prime_small (q : Part b) : q.val ≤ b :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp q.property).2.2)
    (Nat.mem_primeFactors.mp q.property).2.1

theorem alloc (t v K : ℕ) (q : Part b) :
    t ≤ slot t v K q ∧ slot t v K q+size v K ≤ t+extent b v K := by
  refine ⟨Nat.le_add_right ..,?_⟩
  rw [slot,extent,add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ (prime_small q))) _

theorem slot_ok {T P : Expr} (q : Part b) (ht : Runs m s B 1 t T)
    (hp : Runs m s B 1 (size v K) P) (hb : t+extent b v K ≤ B) :
    Runs m s B 5 (slot t v K q) (slotExpr T P q) := by
  have hh := (alloc t v K q).2
  have hl := Nat.le_mul_of_pos_right q.val
    ((by decide : 0<4).trans_le (room_size v K).2.1)
  unfold slot at hh
  exact add_ok ht (mul_ok (lit_ok _ _ (by omega : q.val ≤ B)) hp (by omega)) (by omega)

end BSV2.Appendix.Gen.Emit.Bank
