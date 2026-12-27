import BSV2.AppendixBankExecute

/-! The integral cache header and the numeric prime index suffice for
all component, table and output lookups. This wrapper charges the
argument expressions at each invocation. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n N : ℕ} {A : Machines b}
  {s m w : Mem} {q : Part b}
attribute [local instance] part_ne
open RAM.Tape RAM.Planes
variable {S c L : ℕ} {D : Suite A} {x : BoolGrid k → V (Part.modulus q) L}
open Expr

def runRegs (s : Mem) (t k L d : ℕ) := frame s [d,L,k,t]

def cacheRegs (s : Mem) (t k L d v K : ℕ) :=
  frame (runRegs s t k L d) [size v K,K,v]

def slotCode (q : Part b) := slotExpr (op .add (reg 6) (lit 2)) (reg 0) q

def fetched (q : Part b) : List Expr := [reg 3,reg 4,reg 5,reg 1,reg 2,slotCode q]

def fetch (q : Part b) (c : Cmd) :=
  Cmd.save (Expr.load (reg 3)) (.save (Expr.load (op .add (reg 4) (lit 1)))
    (.save (sizeExpr (reg 1) (reg 0)) (.call (fetched q) c)))

def fetchRegs (s : Mem) (n S t k L d : ℕ) (q : Part b) :=
  replayRegs (cacheRegs s t k L d (ell n) (topWidth (ell n) S))
    (base n S (t+2) q) (ell n) (topWidth (ell n) S) k L d

structure Entry (q : Part b) (m s : Mem) (B n S t k L d : ℕ) : Prop where
  cap : Runs m (runRegs s t k L d) B 2 (ell n) (Expr.load (reg 3))
  top : Runs m (push (runRegs s t k L d) (ell n)) B 4 (topWidth (ell n) S)
    (Expr.load (op .add (reg 4) (lit 1)))
  stride : Runs m (frame (runRegs s t k L d) [topWidth (ell n) S,ell n]) B 31
    (wordsUsed n S) (sizeExpr (reg 1) (reg 0))
  args : Args m (cacheRegs s t k L d (ell n) (topWidth (ell n) S)) B 18
    [d,L,k,topWidth (ell n) S,ell n,base n S (t+2) q] (fetched q)

theorem Cache.entry (h : Cache D n S t m) (s : Mem) (q : Part b)
    (ht : t+length b n S ≤ B) (hk : k ≤ topWidth (ell n) S)
    (hL : L ≤ B) (hd : d ≤ B) : Entry q m s B n S t k L d := by
  let v := ell n
  let K := topWidth v S
  let u := runRegs s t k L d
  let a := push u v
  let z := push a K
  let r := cacheRegs s t k L d v K
  have hh : t+2+extent b v K ≤ B := by rwa [length,← add_assoc] at ht
  have hs : size v K ≤ extent b v K := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hu := (room_size v K).2.2
  have hv := credit_le v K
  have hx : k ≤ K := hk
  constructor
  · exact read_ok (Expr.slot_ok m 3 (s:=u) (x:=t) rfl (show t ≤ B by omega)) h.head.cap (by
      change v ≤ B;omega)
  · have rt := Expr.slot_ok m 4 (s:=a) (x:=t) rfl (show t ≤ B by omega)
    exact read_ok (add_ok rt (lit_ok _ _ (by omega : 1≤B)) (by omega))
      h.head.high (by change K ≤ B;omega)
  · exact size_ok (Expr.slot_ok m 1 (s:=z) (x:=v) rfl (by omega))
      (Expr.slot_ok m 0 (s:=z) (x:=K) rfl (by omega)) (by change size v K ≤ B;omega)
  · have rt := Expr.slot_ok m 6 (s:=r) (x:=t) rfl (show t ≤ B by omega)
    have ru := Expr.slot_ok m 0 (s:=r) (x:=size v K) rfl (show size v K ≤ B by omega)
    have rh := (alloc (t+2) v K q).2.trans hh
    have hm := Nat.le_mul_of_pos_right q.val
      ((by decide : 0<4).trans_le (room_size v K).2.1)
    unfold slot at rh
    have ra := add_ok (add_ok rt (lit_ok _ _ (by omega : 2 ≤ B)) (by omega))
      (mul_ok (lit_ok _ _ (by omega : q.val ≤ B)) ru (by omega)) (by omega)
    exact .cons (Expr.slot_ok m 3 (s:=r) rfl hd) (.cons (Expr.slot_ok m 4 (s:=r) rfl hL)
      (.cons (Expr.slot_ok m 5 (s:=r) (x:=k) rfl (by omega))
      (.cons (Expr.slot_ok m 1 (s:=r) (x:=K) rfl (by omega))
      (.cons (Expr.slot_ok m 2 (s:=r) (x:=v) rfl (by omega)) (.cons ra .nil)))))

theorem Entry.run {c : Cmd} {u : ℕ} (h : Entry q m s B n S t k L d)
    (hc : Cmd.Runs m (fetchRegs s n S t k L d q) B u w c) :
    Cmd.Runs m (runRegs s t k L d) B (58+u) w (fetch q c) :=
  (Cmd.save_ok h.cap (Cmd.save_ok h.top (Cmd.save_ok h.stride
    (Cmd.call_ok h.args hc)))).mono (by omega)

end BSV2.Appendix.Gen.Emit.Bank
