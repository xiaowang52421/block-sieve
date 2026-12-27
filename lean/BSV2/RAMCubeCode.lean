import BSV2.RAMCube
import BSV2.RAMReplay

/-! Direct addressing for a conventional Boolean shear. There is no
list of gates to produce or supply in this implementation. -/
namespace BSV2.RAM.Cube
open Packed.Bits Expr Planes
variable {b k L B j d : ℕ} {s m : Mem}

structure Room (b L k d B : ℕ) : Prop where
  space : Space b L B
  size : d+2^k ≤ B
  two : 2 ≤ B

theorem Room.n (h : Room b L k d B) : 2^k ≤ B := (Nat.le_add_left ..).trans h.size
theorem Room.height (h : Room b L k d B) : k ≤ B := Nat.lt_two_pow_self.le.trans h.n

def indices (s : Mem) (L d k : ℕ) := push (push (push (push s L) d) (2^k)) k
def atIndex (s : Mem) (L d k j i : ℕ) := push (push (indices s L d k) j) i

def active := op .mod (op .shr (reg 0) (reg 1)) (lit 2)
def partner := op .bxor (reg 0) (op .shl (lit 1) (reg 1))
def selfAddr := op .add (reg 4) (reg 0)
def mateAddr := op .add (reg 4) partner
def move (b : ℕ) : Cmd :=
  .store selfAddr (Operation.add b 5 (load selfAddr) (load mateAddr))
def update (b : ℕ) : Cmd := .branch active .skip (move b)
def pass (b : ℕ) : Cmd := .repeatN (reg 2) (update b)
def transform (b : ℕ) : Cmd := .repeatN (reg 0) (pass b)

def row (v : Ix k → V b L) (j : ℕ) (x : Ix k) : V b L :=
  fun l => value (fun a => v a l) j x

def Stored (m : Mem) (d : ℕ) (w : Ix k → V b L) := ∀ x, Rep (w x) (m (d+x.val))

def passState (v : Ix k → V b L) (j r : ℕ) (x : Ix k) : V b L :=
  if x.val < r then row v (j+1) x else row v j x

theorem mate_high (hj : j < k) (x : Ix k) (hx : bit x j = false) :
    bit (flip j x) j = true := by rw [bit_flip _ _ hj,hx]; simp

theorem upper_fixed (v : Ix k → V b L) (hj : j < k) (x : Ix k) (hx : bit x j = true) :
    row v (j+1) x = row v j x := funext (fun _ => same hj hx _)

theorem untouched (v : Ix k → V b L) (hj : j < k) (x : Ix k) (hx : bit x j = true)
    (r : ℕ) : passState v j r x = row v j x := by
  unfold passState
  rw [upper_fixed v hj x hx,ite_self]

theorem partner_lt (x : Ix k) (hj : j < k) : x.val ^^^ 2^j < 2^k :=
  Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by decide) hj)

variable (h : Room b L k d B)
include h

theorem active_ok (s m : Mem) (x : Ix k) (hj : j < k) :
    Runs m (atIndex s L d k j x.val) B 5 ((x.val >>> j) % 2) active := by
  let u := atIndex s L d k j x.val
  have a := slot_ok m 0 (s:=u) (x:=x.val) rfl (x.isLt.le.trans h.n)
  have b' := slot_ok m 1 (s:=u) (x:=j) rfl (hj.le.trans h.height)
  exact mod_ok (right_ok a b') (lit_ok _ _ h.two) (by decide)

theorem partner_ok (s m : Mem) (x : Ix k) (hj : j < k) :
    Runs m (atIndex s L d k j x.val) B 5 (flip j x).val partner := by
  let u := atIndex s L d k j x.val
  have a := slot_ok m 0 (s:=u) (x:=x.val) rfl (x.isLt.le.trans h.n)
  have r := slot_ok m 1 (s:=u) (x:=j) rfl (hj.le.trans h.height)
  have e := exp_ok r ((Nat.pow_le_pow_right (by decide) hj.le).trans h.n)
  rw [show (flip j x).val = x.val ^^^ 2^j from Nat.mod_eq_of_lt (partner_lt x hj)]
  exact op_ok .bxor a e ((partner_lt x hj).le.trans h.n)

theorem move_ok [NeZero b] (s : Mem) (v : Ix k → V b L) (x : Ix k)
    (hj : j < k) (hx : bit x j = false) (hp : Stored m d (passState v j x.val)) :
    ∃ z, Cmd.Runs m (atIndex s L d k j x.val) B (opCost b 4 8 + 4)
      (write m (d+x.val) z) (move b) ∧ Rep (row v (j+1) x) z := by
  let u := atIndex s L d k j x.val
  have hd := h.size
  have hi := slot_ok m 0 (s:=u) (x:=x.val) rfl (x.isLt.le.trans h.n)
  have a := slot_ok m 4 (s:=u) (x:=d) rfl ((Nat.le_add_right d _).trans hd)
  have r := add_ok a hi (by have := x.isLt; omega)
  have p := add_ok a (partner_ok h s m x hj) (by have := (flip j x).isLt; omega)
  have hr := hp x
  have hs := hp (flip j x)
  rw [passState,ite_eq_right (lt_irrefl _)] at hr
  rw [untouched v hj _ (mate_high hj x hx)] at hs
  have e := load_ok r (hr.1.le.trans h.space.fits)
  have g := load_ok p (hs.1.le.trans h.space.fits)
  obtain ⟨z,hz,he⟩ := binary_ok h.space (k:=5) rfl (· + ·) hr hs e g
  refine ⟨z,(Cmd.store_ok r hz).mono ?_,?_⟩
  · change 3+(opCost b 4 8+1) ≤ opCost b 4 8+4
    omega
  rw [show row v (j+1) x = fun i => row v j x i + row v j (flip j x) i from
    funext (fun _ => change hj hx _)]
  exact he

end BSV2.RAM.Cube
