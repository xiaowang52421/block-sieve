import BSV2.AppendixGridRead

/-!
A probe is executed inside an axis loop. Slots 0,3,4,5 hold the
current axis, original flat address, directory and axis mask.
This is preprocessing only, never a packed replay inner loop.
-/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
open Expr
variable {x : Address I} {l : Fin G}

structure Probe (D : Layout I) (m s : Mem) (B h g c : ℕ) (x : Address I) (l : Fin G) : Prop where
  axes : Axes D m h g c
  cutoff : c ≤ B
  length : total I ≤ B
  which : s 0 = l.val
  address : s 3 = D.siteKey x
  head : s 4 = h
  mask : s 5 = g

namespace Probe
variable (p : Probe D m s B h g c x l)

def header := op .add (reg 4) (op .mul (lit 3) (reg 0))
def arity := Expr.load header
def stride := Expr.load (op .add header (lit 1))
def base := Expr.load (op .add header (lit 2))
def letter := op .mod (op .div (reg 3) stride) arity
def entry (f : Fin 3) := Expr.load (op .add (op .add base (op .mul (lit 3) letter))
  (lit f.val))
def enabled := Expr.load (op .add (reg 5) (reg 0))
def cell (f : Fin 3) := branch enabled (entry f) (if f=0 then letter else lit 0)

include p

theorem header_ok : Runs m s B 5 (h+3*l.val) header := by
  have hh := p.axes.directory.frame.trans p.cutoff
  have hl := l.isLt
  exact add_ok (Expr.slot_ok m _ p.head (by omega))
    (mul_ok (lit_ok m s (show 3 ≤ B by omega))
      (Expr.slot_ok m _ p.which (by omega)) (by omega)) (by omega)

theorem arity_ok : Runs m s B 6 (Radix.sizes I l) arity :=
  Expr.read_ok p.header_ok (p.axes.directory.radix l) (address_bounds x p.length l).1

theorem stride_ok : Runs m s B 8 (Radix.weight (Radix.sizes I) l) stride := by
  have hh := p.axes.directory.frame.trans p.cutoff
  have hl := l.isLt
  exact Expr.read_ok (add_ok p.header_ok (lit_ok m s (show 1 ≤ B by omega)) (by omega))
    (p.axes.directory.stride l) (address_bounds x p.length l).2.2

theorem base_ok : Runs m s B 8 (pointer m h l.val) base := by
  have hh := p.axes.directory.frame.trans p.cutoff
  have hl := l.isLt
  exact Expr.read_ok (add_ok p.header_ok (lit_ok m s (show 2 ≤ B by omega)) (by omega))
    rfl ((Nat.le_add_right ..).trans ((p.axes.directory.room l).trans p.cutoff))

theorem letter_ok : Runs m s B 17 (D.letters l (x l)).val letter := by
  have hl : D.siteKey x ≤ B := (Fin.isLt _).le.trans p.length
  have hd := div_ok (Expr.slot_ok m _ p.address hl) p.stride_ok
    (address_bounds x p.length l).2.1
  rw [← Radix.code_digit D.letters x l]
  exact mod_ok hd p.arity_ok (Nat.zero_lt_of_lt (D.letters l (x l)).isLt)

theorem enabled_ok : Runs m s B 4 (m (g+l.val)) enabled := by
  have hh := p.axes.gates.trans p.cutoff
  have hl := l.isLt
  exact load_ok (add_ok (Expr.slot_ok m _ p.mask (by omega))
    (Expr.slot_ok m _ p.which (by omega)) (by omega)) ((p.axes.enabled l).trans (by omega))

theorem entry_ok (f : Fin 3) (he : m (g+l.val) ≠ 0) :
    Runs m s B 31 (label D.letters D.pairs l (x l) f) (entry f) := by
  have hh := p.axes.directory.frame.trans p.cutoff
  have hl := l.isLt
  have hi := (p.axes.directory.entry_lt D.letters l (x l) f).le.trans p.cutoff
  have hp := mul_ok (lit_ok m s (show 3 ≤ B by omega)) p.letter_ok (by omega)
  have ht := add_ok p.base_ok hp (by omega)
  have hf := add_ok ht (lit_ok m s (show f.val ≤ B by omega)) hi
  have ha := p.axes.entry l (x l) f
  rw [ite_eq_right he] at ha
  exact Expr.read_ok hf ha ((label_bound ..).trans (address_bounds x p.length l).1)

theorem cell_ok (f : Fin 3) :
    Runs m s B 36 (label D.letters D.pairs l (x l) f) (cell f) := by
  by_cases he : m (g+l.val)=0
  · have hz := p.enabled_ok
    rw [he] at hz
    have ha := p.axes.entry l (x l) f
    rw [ite_eq_left he] at ha
    rw [← ha]
    have hu : Runs m s B 17 (singleton (D.letters l (x l)).val f)
        (if f=0 then letter else lit 0) := by
      fin_cases f
      · exact p.letter_ok
      · exact (lit_ok m s (Nat.zero_le B)).mono (by decide)
      · exact (lit_ok m s (Nat.zero_le B)).mono (by decide)
    exact (no_ok hz (entry f) hu).mono (by decide)
  · exact yes_ok p.enabled_ok he (p.entry_ok f he) _

end Probe
end BSV2.Appendix.Gen.Emit.Grid
