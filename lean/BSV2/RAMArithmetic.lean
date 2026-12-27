import BSV2.RAMRules
import BSV2.Algorithm

/-! Single-word arithmetic, including subtraction in any nonzero modulus.
The modulus is part of the finite program. -/
namespace BSV2.RAM
open Trace
variable {m s : Mem} {B b x y z i t u : ℕ}

def ModFits (b B : ℕ) : Prop := b*b+2*b ≤ B
theorem ModFits.base (h : ModFits b B) : b ≤ B := by unfold ModFits at h; omega

namespace Expr
variable {a d : Expr}

theorem slot_ok (m : Mem) (i : ℕ) (hi : s i = x) (hx : x ≤ B) :
    Runs m s B 1 x (reg i) := by subst x; exact reg_ok m i hx

theorem read_ok (ha : Runs m s B t x a) (h : m x = z) (hz : z ≤ B) :
    Runs m s B (t+1) z (load a) := by subst z; exact load_ok ha hz

theorem add_ok (ha : Runs m s B t x a) (hd : Runs m s B u y d) (h : x+y ≤ B) :
    Runs m s B (t+(u+1)) (x+y) (op .add a d) := op_ok .add ha hd h

theorem mul_ok (ha : Runs m s B t x a) (hd : Runs m s B u y d) (h : x*y ≤ B) :
    Runs m s B (t+(u+1)) (x*y) (op .mul a d) := op_ok .mul ha hd h

theorem sub_ok (ha : Runs m s B t x a) (hd : Runs m s B u y d) :
    Runs m s B (t+(u+2)) (x-y) (op .sub a d) :=
  op_ok .sub ha hd ((Nat.sub_le x y).trans (result_le ha))

theorem div_ok (ha : Runs m s B t x a) (hd : Runs m s B u y d) (h : 0 < y) :
    Runs m s B (t+(u+1)) (x/y) (op .div a d) :=
  op_ok .div ha hd ((Nat.div_le_self _ _).trans (result_le ha)) (by simp [Op.legal,h.ne'])

theorem mod_ok (ha : Runs m s B t x a) (hd : Runs m s B u y d) (h : 0 < y) :
    Runs m s B (t+(u+1)) (x%y) (op .mod a d) :=
  op_ok .mod ha hd ((Nat.mod_le _ _).trans (result_le ha)) (by simp [Op.legal,h.ne'])

def plus (b : ℕ) (a d : Expr) := op .mod (op .add a d) (lit b)
def times (b : ℕ) (a d : Expr) := op .mod (op .mul a d) (lit b)
def minus (b : ℕ) (a d : Expr) := op .mod (op .sub (op .add a (lit b)) d) (lit b)

variable [NeZero b] {p q : ZMod b}

theorem val_fits (hb : ModFits b B) (p : ZMod b) : p.val ≤ B := (ZMod.val_lt p).le.trans hb.base

theorem plus_ok (hb : ModFits b B) (ha : Runs m s B t p.val a) (hd : Runs m s B u q.val d) :
    Runs m s B (t+u+3) (p+q).val (plus b a d) := by
  have h1 := ZMod.val_lt p
  have h2 := ZMod.val_lt q
  have h := add_ok ha hd (by unfold ModFits at hb; omega)
  rw [ZMod.val_add]
  exact (mod_ok h (lit_ok _ _ hb.base) (NeZero.pos b)).mono (by omega)

theorem times_ok (hb : ModFits b B) (ha : Runs m s B t p.val a) (hd : Runs m s B u q.val d) :
    Runs m s B (t+u+3) (p*q).val (times b a d) := by
  have h := mul_ok ha hd ((Nat.mul_le_mul (ZMod.val_lt p).le (ZMod.val_lt q).le).trans
    (by unfold ModFits at hb; omega))
  rw [ZMod.val_mul]
  exact (mod_ok h (lit_ok _ _ hb.base) (NeZero.pos b)).mono (by omega)

theorem val_minus (p q : ZMod b) : (p-q).val = (p.val+b-q.val) % b := by
  have h : q.val ≤ p.val+b := (ZMod.val_lt q).le.trans (Nat.le_add_left _ _)
  rw [← ZMod.val_natCast, Nat.cast_sub h, Nat.cast_add]
  simp

theorem minus_ok (hb : ModFits b B) (ha : Runs m s B t p.val a) (hd : Runs m s B u q.val d) :
    Runs m s B (t+u+6) (p-q).val (minus b a d) := by
  have h1 := ZMod.val_lt p
  have h := add_ok ha (lit_ok _ _ hb.base) (by unfold ModFits at hb; omega)
  rw [val_minus]
  exact (mod_ok (sub_ok h hd) (lit_ok _ _ hb.base) (NeZero.pos b)).mono (by omega)

/-- The term may depend on index i and on the original registers.
The current accumulator occupies slot 0, the index occupies slot 1. -/
def sumMod (b : ℕ) (count term : Expr) := fold count (lit 0) (plus b (reg 0) term)

theorem sum_ok (hb : ModFits b B) (ha : Runs m s B t x a) (f : ℕ → ZMod b)
    (hd : ∀ i < x, ∀ v : ZMod b, Runs m (push (push s i) v.val) B u (f i).val d) :
    Runs m s B (t+3+x*(u+7)) (∑ i ∈ Finset.range x, f i).val (sumMod b a d) := by
  let S (i : ℕ) := ∑ j ∈ Finset.range i, f j
  have h (i : ℕ) (hi : i < x) :
      Runs m (push (push s i) (S i).val) B (u+4) (S (i+1)).val (plus b (reg 0) d) := by
    have hreg := reg_ok m 0 (s:=push (push s i) (S i).val) (val_fits hb (S i))
    have e := plus_ok hb (p:=S i) hreg (hd _ hi (S i))
    rw [show S (i+1) = S i + f i from Finset.sum_range_succ _ _]
    exact e.mono (by omega)
  refine (fold_ok ha (lit_ok _ _ (Nat.zero_le B)) (result_le ha) (fun i => (S i).val)
    (by simp [S]) h).mono ?_
  exact le_of_eq (by ring)

end Expr
end BSV2.RAM
