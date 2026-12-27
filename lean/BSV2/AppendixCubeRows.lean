import BSV2.AppendixCubeSchedule

/-!
A second implementation needs no descriptors. Rows are consecutive
packed cubes of common width. The destination may begin earlier than
the source, at the same place, or after the complete source interval.
-/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM RAM.Tape RAM.Planes Tensor
variable {b k L B a d t n S i j N : ℕ} {m s w : Mem}
  {x : BoolGrid k → V b L}
variable {P : Plan b} {M r : ℕ}
variable {o : ℕ} {p : Bool} {z : Fin M → BoolGrid k → V b L}

def rowJobs (a o : ℕ) (p : Bool) (z : Fin M → BoolGrid k → V b L)
    (i : Fin M) : Job b :=
  ⟨k,L,a+i.val*2^k,o+i.val*2^k,p,z i⟩

def Rows (m : Mem) (a : ℕ) (z : Fin M → BoolGrid k → V b L) :=
  ∀ i, Loaded (cubeCode k) m (a+i.val*2^k) (z i)

structure Stripe (P : Plan b) (B d L k M a o : ℕ) : Prop where
  space : Planes.Space b L B
  two : 2 ≤ B
  level : k ≤ P.cap
  src : a+M*2^k ≤ d
  dst : o+M*2^k ≤ d
  shift : o ≤ a ∨ a+M*2^k ≤ o
  keep : P.stop ≤ o
  room : d+P.area k ≤ B

theorem row_end (i : Fin M) (k : ℕ) : i.val*2^k + 2^k ≤ M*2^k := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ i.isLt

theorem row_order {i j : Fin M} (h : i < j) (k : ℕ) :
    i.val*2^k + 2^k ≤ j.val*2^k := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h

variable (h : Stripe P B d L k M a o)

theorem Stripe.request (h : Stripe P B d L k M a o) (i : Fin M) :
    Request P B d L k (a+i.val*2^k) (o+i.val*2^k) := by
  have he := row_end i k
  have ha := h.src
  have ho := h.dst
  have ht := h.keep
  exact ⟨h.space,h.two,h.level,by omega,by omega,by omega,h.room⟩

theorem Stripe.schedule (h : Stripe P B d L k M a o)
    (p : Bool) (z : Fin M → BoolGrid k → V b L) :
    Schedule P B d (rowJobs a o p z) := by
  refine ⟨h.request,?_,?_⟩
  · intro i j hij
    have hi := row_order hij k
    have hj := row_end j k
    have ho := h.shift
    simp only [Job.avoids,rowJobs]
    omega
  · intro i j hij
    have hi := row_order hij k
    simp only [Job.avoids,rowJobs]
    omega

open Expr

def rowRegs (s : Mem) (M d L k t a o : ℕ) (p : Bool) :=
  frame s [M,d,L,k,t,a,o,p.toNat]

def rowAddr (j : ℕ) :=
  op .add (reg j) (op .mul (reg 0) (op .shl (lit 1) (reg 4)))

def rowArgs : List Expr := [reg 2,reg 3,reg 4,reg 5,rowAddr 6,rowAddr 7,reg 8]

def Driver.rows (D : Driver) := D.batch rowArgs

theorem Stripe.lookups [NeZero b] (hp : P.Sound) (h : Stripe P B d L k M a o)
    (s m : Mem) (p : Bool) (z : Fin M → BoolGrid k → V b L) :
    Lookups P B d (rowJobs a o p z) m (rowRegs s M d L k P.base a o p) 26 rowArgs := by
  intro i w _
  let u := push (rowRegs s M d L k P.base a o p) i.val
  have hl := h.request i
  have hd := (Nat.le_add_right ..).trans h.room
  have ht := hp.header.trans (hl.keep.trans ((Nat.le_add_right ..).trans (hl.dst.trans hd)))
  have ha := (Nat.le_add_right ..).trans (hl.src.trans hd)
  have ho := (Nat.le_add_right ..).trans (hl.dst.trans hd)
  have hn := (Nat.le_add_left ..).trans (hl.src.trans hd)
  have hi := (Nat.le_mul_of_pos_right i.val (Nat.one_le_two_pow (n:=k))).trans
    ((Nat.le_add_left ..).trans ha)
  have hu := Expr.slot_ok w 0 (s:=u) (x:=i.val) rfl hi
  have h₁ := Expr.slot_ok w 2 (s:=u) (x:=d) rfl hd
  have h₂ := Expr.slot_ok w 3 (s:=u) (x:=L) rfl (Nat.lt_two_pow_self.le.trans h.space.span)
  have h₃ := Expr.slot_ok w 4 (s:=u) (x:=k) rfl (Nat.lt_two_pow_self.le.trans hn)
  have h₄ := Expr.slot_ok w 5 (s:=u) (x:=P.base) rfl ht
  have hf := Expr.slot_ok w 8 (s:=u) (x:=p.toNat) rfl
    (p.toNat_le.trans (Nat.one_le_two_pow.trans hn))
  have hz := mul_ok hu (pow2_ok h₃ hn) ((Nat.le_add_left ..).trans ha)
  have h₅ := add_ok (Expr.slot_ok w 6 rfl ((Nat.le_add_right ..).trans ha)) hz ha
  have h₆ := add_ok (Expr.slot_ok w 7 rfl ((Nat.le_add_right ..).trans ho)) hz ho
  exact ⟨26,le_rfl,.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄
    (.cons h₅ (.cons h₆ (.cons hf .nil))))))⟩

end BSV2.Appendix.Gen.Emit.Bank
