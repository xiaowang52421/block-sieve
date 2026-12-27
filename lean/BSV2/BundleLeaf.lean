import BSV2.BundleAccess

/-! Concrete full-hit instructions. One side adds a shifted input word
to a private accumulator. The other side scatters a shifted product to
a global reduction table. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle
open BSV2.Bundle renaming limit → packetLimit, slots → packetSlots
open Prefix (location capacity)
variable {n b v D p B q a o x r : ℕ} {m s : Mem} {u : Node} {F : ℕ → ZMod b}

def gatherLeaf : Cmd := .store (reg 15)
  (op .add (load (reg 15)) (op .shl (load atLeaf) shiftBits))
def scatterLeaf : Cmd := Prefix.postCell (reg 17) atLeaf (op .shr (reg 15) shiftBits)

theorem gather_ok [NeZero b] (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (hu : Node.Sound n v u) (he : u.tail*part v u.level ≤ n.sqrt)
    (ht : Prefix.Table m n a F) (ha : a+capacity n ≤ B) (ho : o ≤ B)
    (hs : s 2=a) (hs' : s 3=o) (ht' : s 4=bits n) (hx : m o+Node.forward n v F u ≤ B)
    (q : ℕ) :
    Cmd.Runs m (inside s n D p q u) B 30 (write m o (m o+Node.forward n v F u)) gatherLeaf := by
  have hm := ht.request h.large h.reg.toOrdinary (row_cut hu.pos u.level) hu.fits hu.divides
    (Nat.mul_comm _ _ ▸ he)
  rw [part_degree hu.pos hu.depth] at hm
  have A := atLeaf_ok h hp hu he q hs ha
  have S := shiftBits_ok h hu m q ht'
  have O := slot_ok m 15 (s:=inside s n D p q u) hs' ho
  have hh : prefixWord n (part v u.level) u.tail F ≤ Node.forward n v F u :=
    Nat.le_mul_of_pos_right _ (pow_pos (base_pos n) _)
  have X := read_ok A hm (hh.trans (by omega))
  have heq : prefixWord n (part v u.level) u.tail F <<< (bits n*u.shift) =
      Node.forward n v F u := by rw [Nat.shiftLeft_eq,pow_mul]; rfl
  have L := left_ok X S (heq.le.trans (by omega))
  rw [heq] at L
  exact Cmd.store_ok O (add_ok (load_ok O (by omega)) L hx)

def scatterAt (b n v a x : ℕ) (u : Node) (m : Mem) :=
  Prefix.post b n a (leaf v u) u.level (x/base n^u.shift) m

theorem scatter_ok (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (hu : Node.Sound n v u) (he : u.tail*part v u.level ≤ n.sqrt)
    (ht : Prefix.Account b n a m) (ha : a+capacity n ≤ B)
    (hs : s 2=a) (hs' : s 3=x) (ht' : s 4=bits n) (hr : s 5=r)
    (hf : Prefix.reducer n b r m) (hr' : r+packetLimit n ≤ a)
    (hx : Radix.Clean (base n) b (packetSlots n) x) (q : ℕ) :
    Cmd.Runs m (inside s n D p q u) B 51 (scatterAt b n v a x u m) scatterLeaf := by
  have A := atLeaf_ok h hp hu he q hs ha
  have S := shiftBits_ok h hu m q ht'
  have H : r+packetLimit n ≤ B := by omega
  have hh : x < packetLimit n := hx.1
  have X := slot_ok m 15 (s:=inside s n D p q u) hs' (by omega : x≤B)
  have R := slot_ok m 17 (s:=inside s n D p q u) hr (by omega : r≤B)
  have L := right_ok X S
  rw [Nat.shiftRight_eq_div_pow,pow_mul] at L
  exact Prefix.post_ok h.large ht (legal hu he) H hf A L R (hx.right _)

end BSV2.RAM.Packets
