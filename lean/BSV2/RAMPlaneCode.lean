import BSV2.RAMPlanes

/-! A finite expression for each binary operation on the fixed ring.
Neither the list of clauses nor its instruction bound depends on the
number of lanes. The evaluator charges for every repeated operand. -/
namespace BSV2.RAM
open Expr Trace
variable {m s : Mem} {b L B x y i k t u : ℕ} {a d : Expr}

namespace Expr
theorem right_ok (ha : Runs m s B t x a) (hd : Runs m s B u y d) :
    Runs m s B (t+(u+1)) (x >>> y) (op .shr a d) :=
  op_ok .shr ha hd ((Nat.shiftRight_le x y).trans (result_le ha))

theorem left_ok (ha : Runs m s B t x a) (hd : Runs m s B u y d) (h : x <<< y ≤ B) :
    Runs m s B (t+(u+1)) (x <<< y) (op .shl a d) :=
  op_ok .shl ha hd h

theorem exp_ok (hd : Runs m s B u y d) (h : 2^y ≤ B) :
    Runs m s B (u+2) (2^y) (op .shl (lit 1) d) := by
  have h1 : 1 ≤ B := (Nat.pow_pos (by decide : 0 < 2)).trans_le h
  have e := left_ok (lit_ok _ _ h1) hd (by rwa [Nat.one_shiftLeft])
  rw [Nat.one_shiftLeft] at e
  exact e.mono (by omega)

theorem and_ok (ha : Runs m s B t x a) (hd : Runs m s B u y d) :
    Runs m s B (t+(u+1)) (x &&& y) (op .band a d) :=
  op_ok .band ha hd (Nat.and_le_left.trans (result_le ha))

theorem or_ok (ha : Runs m s B t x a) (hd : Runs m s B u y d) (h : x ||| y ≤ B) :
    Runs m s B (t+(u+1)) (x ||| y) (op .bor a d) :=
  op_ok .bor ha hd h
end Expr

namespace Planes

structure Space (b L B : ℕ) : Prop where
  base : b ≤ B
  fits : 2^(b*L) ≤ B

theorem Space.total (h : Space b L B) : b*L ≤ B :=
  Nat.lt_two_pow_self.le.trans h.fits

variable [NeZero b]

theorem Space.span (h : Space b L B) : 2^L ≤ B :=
  (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (NeZero.pos b))).trans h.fits

theorem Space.lanes (h : Space b L B) : L ≤ B := Nat.lt_two_pow_self.le.trans h.span

def shift (k i : ℕ) := op .mul (lit i) (reg k)
def spanE (k : ℕ) := op .shl (lit 1) (reg k)
def placeE (k i : ℕ) (e : Expr) := op .shl (op .mod e (spanE k)) (shift k i)

def clauseE (k : ℕ) (f : ZMod b → ZMod b → ZMod b) (p : ZMod b × ZMod b)
    (a d : Expr) : Expr :=
  placeE k (f p.1 p.2).val
    (op .band (op .shr a (shift k p.1.val)) (op .shr d (shift k p.2.val)))

def combineE (k : ℕ) (f : ZMod b → ZMod b → ZMod b) (a d : Expr) :
    List (ZMod b × ZMod b) → Expr
  | [] => lit 0
  | p::ps => op .bor (clauseE k f p a d) (combineE k f a d ps)

def binary (k : ℕ) (f : ZMod b → ZMod b → ZMod b) (a d : Expr) :=
  combineE k f a d (pairs b)

def opCost (b t u : ℕ) := 1+(pairs b).length*(t+u+18)

variable (h : Space b L B) (hk : s k = L)
include h hk

theorem span_ok (m : Mem) : Runs m s B 3 (2^L) (spanE k) :=
  exp_ok (slot_ok m k hk h.lanes) h.span

theorem shift_ok (m : Mem) (hi : i < b) : Runs m s B 3 (i*L) (shift k i) :=
  mul_ok (lit_ok _ _ (hi.le.trans h.base)) (slot_ok m k hk h.lanes)
    ((Nat.mul_le_mul_right L hi.le).trans h.total)

theorem place_ok (hi : i < b) (ha : Runs m s B t x a) :
    Runs m s B (t+8) (place L i x) (placeE k i a) := by
  have h' := left_ok (mod_ok ha (span_ok h hk m) (by positivity)) (shift_ok h hk m hi)
    ((place_lt hi L x).le.trans h.fits)
  exact h'

variable (f : ZMod b → ZMod b → ZMod b)

theorem clause_ok (p : ZMod b × ZMod b) (ha : Runs m s B t x a) (hd : Runs m s B u y d) :
    Runs m s B (t+u+17) (clause L f p x y) (clauseE k f p a d) := by
  have l := right_ok ha (shift_ok h hk m (ZMod.val_lt p.1))
  have r := right_ok hd (shift_ok h hk m (ZMod.val_lt p.2))
  exact (place_ok h hk (ZMod.val_lt (f p.1 p.2)) (and_ok l r)).mono (by omega)

theorem combine_ok (ps : List (ZMod b × ZMod b))
    (ha : Runs m s B t x a) (hd : Runs m s B u y d) :
    Runs m s B (1+ps.length*(t+u+18)) (combine L f x y ps) (combineE k f a d ps) := by
  induction ps with
  | nil => simp only [combine,combineE,List.length_nil,zero_mul,add_zero]; exact lit_ok _ _ (Nat.zero_le _)
  | cons p ps ih =>
    have g := or_ok (clause_ok h hk f p ha hd) ih ((combine_lt f L x y (p::ps)).le.trans h.fits)
    refine g.mono ?_
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem binary_ok {v w : V b L} (hv : Rep v x) (hw : Rep w y)
    (ha : Runs m s B t x a) (hd : Runs m s B u y d) :
    ∃ z, Runs m s B (opCost b t u) z (binary k f a d) ∧ Rep (fun i => f (v i) (w i)) z :=
  ⟨_,combine_ok h hk f _ ha hd,combine_rep f hv hw⟩

end Planes
end BSV2.RAM
