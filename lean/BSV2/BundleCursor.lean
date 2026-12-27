import BSV2.BundleAddress

/-! Reading arbitrary occupied rows of a factor page from the loop
cursor. All address expressions use the saved page base. -/
namespace BSV2.RAM.Prefix
open Expr BSV2.Bundle
open Boundary (tau)
variable {n b d a f v u i j k B z r t l x : ℕ} {m s : Mem} {e g : Expr}

structure Cursor (n b d a f v i B : ℕ) (m s : Mem) : Prop where
  room : Space n b d a f B
  good : Legal n v i
  book : Factors.Book m (Factors.address d n v) v v
  ix : s 0 = i
  page : s 3 = Factors.address d n v
  number : s 4 = v
  size : s 8 = n
  area : s 9 = a
  input : s 10 = f
  pitch : s 11 = step n
  length : s 12 = bits n
  count : s 13 = BSV2.Bundle.slots n
  bound : s 14 = BSV2.Bundle.limit n

theorem cursor (h : Space n b d a f B) (g : Legal n v i) (hf : Factors.Complete m d n 0 n.sqrt)
    (s : Mem) (z r : ℕ) :
    Cursor n b d a f v i B m (rowRegs (regs s n d a f) d n z v r i) :=
  ⟨h,g,hf _ g.pos (mem_initial.mp g.1).2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def fieldE (k : ℕ) (e : Expr) :=
  load (op .add (op .add (op .add (reg 3) (lit 1)) (op .mul (lit 4) e)) (lit k))
def locE (e g : Expr) :=
  op .add (reg 9) (op .add (op .mul e (op .add (reg 8) (lit 1))) g)

namespace Cursor
variable (h : Cursor n b d a f v i B m s)
include h

theorem R : Runs m s B 1 i (reg 0) :=
  slot_ok m _ h.ix (h.good.level.trans ((Nat.le_add_right _ _).trans h.room.low))

theorem V : Runs m s B 1 v (reg 4) :=
  slot_ok m _ h.number (h.good.le.trans ((Nat.le_add_right _ _).trans h.room.low))

theorem field (hg : Runs m s B t j e) (hj : j ≤ degree v) (hk : k < 4)
    (he : m (Factors.line (Factors.address d n v) j+k)=x) (hx : x ≤ n) :
    Runs m s B (t+9) x (fieldE k e) := by
  have hr := Factors.room (h.room.factors.trans (h.room.walk s).room) h.good.le
  have hh := h.good.depth
  have hb := h.room.low
  unfold Factors.line at hr
  have P := slot_ok m _ h.page (by omega : Factors.address d n v ≤ B)
  have A := add_ok P (lit_ok _ _ (by omega : 1 ≤ B)) (by omega)
  have M := mul_ok (lit_ok _ _ (by omega : 4 ≤ B)) hg (by omega)
  have W := add_ok (add_ok A M (by omega)) (lit_ok _ _ (by omega : k ≤ B)) (by omega)
  exact (read_ok W he (by omega)).mono (by omega)

theorem address (hu : Runs m s B t u e) (hj : Runs m s B l j g) (hc : Legal n u j) :
    Runs m s B (t+l+7) (location a n u j) (locE e g) := by
  have hn := h.room.low
  have hp := h.room.area
  have hm := hc.inside
  unfold key at hm
  have A := slot_ok m _ h.area (by omega : a ≤ B)
  have N := slot_ok m _ h.size (by omega : n ≤ B)
  have D := add_ok N (lit_ok _ _ (by omega : 1 ≤ B)) (by omega)
  have Q := mul_ok hu D (by omega)
  exact (add_ok A (add_ok Q hj (by omega)) (by omega)).mono (by omega)

theorem load_tau (hg : Runs m s B t j e) (hj : j ≤ degree v) :
    Runs m s B (t+9) (tau (part v j)) (fieldE 1 e) :=
  h.field hg hj (by decide) (book_row h.book h.good.pos hj).divisors
    ((Factors.count_le h.good.pos _).trans h.good.le)

end Cursor

def thisLoc := locE (reg 4) (reg 0)
def prevIx := op .sub (reg 0) (lit 1)
def upperLoc := locE (reg 4) prevIx
def primeE := fieldE 2 (reg 0)
def powerE := fieldE 3 (reg 0)
def lowerLoc := locE (op .div (reg 4) primeE) (op .sub (reg 0) (op .eq powerE (lit 1)))
def jumpE := op .add (op .mul (reg 11) (fieldE 1 prevIx)) (lit 1)

end BSV2.RAM.Prefix
