import BSV2.RAMMaskCode

/-! One packed butterfly. Both rows, both masks and all shifts fit in
a word with one extra bit plane. -/
namespace BSV2.RAM.Tile
open Packed.Bits Expr Planes
variable {b k B j x y d i : ℕ} {s m : Mem}

structure Room (b k B d : ℕ) : Prop where
  space : Space b (2^k) B
  extra : 2^((b+1)*2^k) ≤ B
  storage : d+2^k+2^k ≤ B

theorem Room.cube (h : Room b k B d) : Cube.Room b (2^k) k d B := by
  have h1 := h.storage
  have hp : 0 < 2^k := by positivity
  exact ⟨h.space,by omega,by omega⟩

theorem Room.shl (h : Room b k B d) (hj : j < k) (hy : y < 2^(b*2^k)) :
    y <<< 2^j ≤ B := by
  rw [Nat.shiftLeft_eq]
  refine (Nat.mul_le_mul_right _ hy.le).trans ?_
  rw [← pow_add]
  apply le_trans _ h.extra
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hj.le) _

def indices (s : Mem) (k d : ℕ) := push (push (push (push s (d+2^k)) d) (2^k)) k
def flags (s : Mem) (b k d j : ℕ) :=
  push (push (push (indices s k d) j) (mask j false (b*2^k))) (mask j true (b*2^k))

def thisRow := load (op .add (reg 6) (reg 0))
def otherRow := load (op .add (reg 6) (op .bxor (reg 0) (op .shl (lit 1) (reg 3))))
def combineRows (f : Bool) :=
  let u := if f then 1 else 2
  let v := if f then 2 else 1
  let step := if f then Op.shr else Op.shl
  op .bor (op .band thisRow (reg u)) (op .band (op step otherRow
    (op .shl (lit 1) (reg 3))) (reg v))

def butterfly := branch (testBitE 0 3) (combineRows true) (combineRows false)

variable {M : Ix k → V b (2^k)} (h : Room b k B d)
include h

theorem reads_ok (s : Mem) (hj : j < k) (i : Ix k) (hp : Cube.Stored m d M) :
    let v := push (flags s b k d j) i.val
    Runs m v B 4 (m (d+i.val)) thisRow ∧
    Runs m v B 8 (m (d+(flip j i).val)) otherRow := by
  let v := push (flags s b k d j) i.val
  have hd := h.cube.size
  have a := slot_ok m 0 (s:=v) (x:=i.val) rfl (i.isLt.le.trans h.cube.n)
  have r := slot_ok m 3 (s:=v) (x:=j) rfl (hj.le.trans h.cube.height)
  have l := slot_ok m 6 (s:=v) (x:=d) rfl ((Nat.le_add_right d _).trans hd)
  have e := exp_ok r ((Nat.pow_le_pow_right (by decide) hj.le).trans h.cube.n)
  have g := op_ok .bxor a e ((Cube.partner_lt i hj).le.trans h.cube.n)
  change Runs m v B 5 (i.val ^^^ 2^j) _ at g
  rw [← pair_val hj] at g
  exact ⟨load_ok (add_ok l a (by have := i.isLt; omega)) ((hp _).1.le.trans h.space.fits),
    load_ok (add_ok l g (by have := (flip j i).isLt; omega)) ((hp _).1.le.trans h.space.fits)⟩

theorem combine_ok (s : Mem) (hj : j < k) (i : Ix k) (hp : Cube.Stored m d M) (f : Bool) :
    Runs m (push (flags s b k d j) i.val) B 21
      (weave j (b*2^k) f (m (d+i.val)) (m (d+(flip j i).val))) (combineRows f) := by
  let v := push (flags s b k d j) i.val
  obtain ⟨a,g⟩ := reads_ok h s hj i hp
  have r := slot_ok m 3 (s:=v) (x:=j) rfl (hj.le.trans h.cube.height)
  have e := exp_ok r ((Nat.pow_le_pow_right (by decide) hj.le).trans h.cube.n)
  have high' := slot_ok m 1 (s:=v) (x:=mask j true (b*2^k)) rfl
    ((mask_lt ..).le.trans h.space.fits)
  have low' := slot_ok m 2 (s:=v) (x:=mask j false (b*2^k)) rfl
    ((mask_lt ..).le.trans h.space.fits)
  have hb := (weave_lt j (b*2^k) f (m (d+i.val)) (m (d+(flip j i).val))).le.trans h.space.fits
  cases f
  · have hs := left_ok g e (h.shl hj (hp (flip j i)).1)
    exact or_ok (and_ok a low') (and_ok hs high') hb
  · exact or_ok (and_ok a high') (and_ok (right_ok g e) low') hb

theorem butterfly_ok [NeZero b] (s : Mem) (hj : j < k) (i : Ix k) (hp : Cube.Stored m d M) :
    ∃ z, Runs m (push (flags s b k d j) i.val) B 27 z butterfly ∧ Rep (round j M i) z := by
  let v := push (flags s b k d j) i.val
  have a := test_ok m h.cube.two (s:=v) (i:=0) (u:=3) (r:=i.val) (j:=j)
    rfl (i.isLt.le.trans h.cube.n) rfl (hj.le.trans h.cube.height)
  have c := combine_ok h s hj i hp (bit i j)
  refine ⟨_,?_,weave_rep hj (bit i j) (hp i) (hp (flip j i))⟩
  cases he : bit i j with
  | true =>
    rw [(Cube.active_one i j).mp he] at a
    rw [he] at c
    exact yes_ok a (by decide) c (combineRows false)
  | false =>
    rw [(bit_test i.val j false).mpr he] at a
    rw [he] at c
    exact no_ok a (combineRows true) c

end BSV2.RAM.Tile
