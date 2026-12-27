import BSV2.RAMLayout
import BSV2.RAMScale

/-! Address generation and actual table lookups with zero handled
before division. All register locations in the syntax are fixed. -/
namespace BSV2.RAM
open Expr Trace
variable {n b B q i j c x t : ℕ} {m s : Mem} {a : Expr}

structure FitsTables (b n B : ℕ) : Prop where
  modulus : ModFits b B
  words : (n+2)^3 ≤ B

namespace FitsTables
variable (h : FitsTables b n B)
include h
theorem size : n ≤ B := (Nat.le_add_right _ 2).trans (scale_small h.words).2.2
theorem nodes : 2*n.sqrt+2 ≤ B := by
  have := (scale_small h.words).2.1
  have := Nat.sqrt_le_self n
  omega
theorem address : 3*(2*n.sqrt)+3 ≤ B := by
  have hb := h.words
  nlinarith [Nat.sqrt_le_self n,Nat.zero_le (n^3),Nat.zero_le (n^2)]
theorem square : n*n ≤ B := by nlinarith [(scale_small h.words).1]
theorem count : slots n ≤ B := (slots_le n).trans (by have := h.nodes; omega)
theorem one : 1 ≤ B := by have := h.address; omega
end FitsTables

structure Context (s : Mem) (n i j : ℕ) : Prop where
  input : s i = n
  root : s j = n.sqrt

def slotsE (i j : ℕ) : Expr := op .add (reg j) (op .div (reg i) (op .add (reg j) (lit 1)))

def keyE (i j : ℕ) (a : Expr) : Expr :=
  branch (op .lt (reg j) a) (op .add (reg j) (op .div (reg i) a)) a

def entryE (i j : ℕ) (a : Expr) : Expr :=
  branch (op .lt (reg j) a) (op .div (reg i) (op .sub a (reg j))) a

def cellE (c : ℕ) (a : Expr) : Expr := op .add (op .mul (lit 3) a) (lit c)
def lookupE (i j c : ℕ) (a : Expr) : Expr := branch a (load (cellE c (keyE i j a))) (lit 0)

variable (h : FitsTables b n B)
include h
theorem slots_ok (m : Mem) (hs : Context s n i j) : Runs m s B 7 (slots n) (slotsE i j) := by
  have a := slot_ok m i hs.input h.size
  have b' := slot_ok m j hs.root ((Nat.sqrt_le_self n).trans h.size)
  have e := add_ok b' (lit_ok _ _ h.one) (by have := h.nodes; omega)
  exact add_ok b' (div_ok a e (Nat.succ_pos _)) h.count

theorem key_ok (hs : Context s n i j) (ha : Runs m s B t q a) (hq : q ∈ quotients n) :
    Runs m s B (2*t+7) (key n q) (keyE i j a) := by
  have u := slot_ok m i hs.input h.size
  have v := slot_ok m j hs.root ((Nat.sqrt_le_self n).trans h.size)
  have e := lt_ok v ha h.one
  have hq' := (mem_initial.mp (key_mem hq)).2.trans h.count
  unfold key at hq' ⊢
  split
  next hlt =>
    rw [ite_eq_left hlt] at hq'
    exact (yes_ok e (by simp [hlt]) (add_ok v (div_ok u ha (quotient_pos hq)) hq') a).mono (by omega)
  next hlt =>
    rw [ite_eq_right hlt] at e
    exact (no_ok e (op .add (reg j) (op .div (reg i) a)) ha).mono (by omega)

theorem entry_ok (hs : Context s n i j) (ha : Runs m s B t x a) :
    Runs m s B (2*t+8) (entry n x) (entryE i j a) := by
  have u := slot_ok m i hs.input h.size
  have v := slot_ok m j hs.root ((Nat.sqrt_le_self n).trans h.size)
  have e := lt_ok v ha h.one
  unfold entry
  split
  next hlt => exact (yes_ok e (by simp [hlt]) (div_ok u (sub_ok ha v) (by omega)) a).mono (by omega)
  next hlt =>
    rw [ite_eq_right hlt] at e
    exact (no_ok e (op .div (reg i) (op .sub a (reg j))) ha).mono (by omega)

theorem cell_ok (hc : c < 3) (ha : Runs m s B t x a) (hx : x ∈ initial (slots n)) :
    Runs m s B (t+4) (cell c x) (cellE c a) := by
  have hb := h.address
  have hn := (mem_initial.mp hx).2.trans (slots_le n)
  have u := mul_ok (lit_ok _ _ (show 3 ≤ B by omega)) ha (by omega)
  exact (add_ok u (lit_ok _ _ (show c ≤ B by omega)) (by omega)).mono (by omega)

theorem load_table [NeZero b] {F : ℕ → ZMod b} (hc : c < 3) (hf : Holds n c F m)
    (hs : Context s n i j) (ha : Runs m s B t q a) (hq : q ∈ quotients n) :
    Runs m s B (2*t+12) (F q).val (load (cellE c (keyE i j a))) :=
  read_ok (cell_ok h hc (key_ok h hs ha hq) (key_mem hq)) (hf q hq) (val_fits h.modulus _)

theorem lookup_ok [NeZero b] {F : ℕ → ZMod b} (hc : c < 3) (hf : Holds n c F m)
    (hs : Context s n i j) (ha : Runs m s B t q a) (hq : q = 0 ∨ q ∈ quotients n) :
    Runs m s B (3*t+13) (readAt F q).val (lookupE i j c a) := by
  rcases hq with rfl|hq
  · rw [readAt,ite_eq_left rfl,ZMod.val_zero]
    exact (no_ok ha (load (cellE c (keyE i j a))) (lit_ok _ _ (Nat.zero_le _))).mono (by omega)
  · have he := (quotient_pos hq).ne'
    rw [readAt,ite_eq_right he]
    exact (yes_ok ha he (load_table h hc hf hs ha hq) (lit 0)).mono (by omega)

end BSV2.RAM
