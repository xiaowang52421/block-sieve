import BSV2.BundleTraverse

/-! Common addressing for both leaf actions, and a frame rule for
one result interval and one disjoint reusable traversal buffer. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle
open Prefix (Legal capacity location)
variable {n b v D p B q a o x y j k : ℕ} {m s w z : Mem} {u : Node}

def Twin (a j p k : ℕ) (m w : Mem) :=
  ∀ i, (i<a ∨ a+j ≤ i) → (i<p ∨ p+k ≤ i) → w i = m i

theorem Twin.refl (m : Mem) (a j p k : ℕ) : Twin a j p k m m := fun _ _ _ => rfl
theorem Twin.left (h : Twin a j p k m w) (hk : Keeps a j w z) : Twin a j p k m z :=
  fun i hi ht => (hk i hi).trans (h i hi ht)
theorem Twin.right (h : Twin a j p k m w) (hk : Keeps p k w z) : Twin a j p k m z :=
  fun i hi ht => (hk i ht).trans (h i hi ht)
theorem Twin.trans (h : Twin a j p k m w) (ht : Twin a j p k w z) : Twin a j p k m z :=
  fun i hi hk => (ht i hi hk).trans (h i hi hk)
theorem Twin.subset (h : Twin a j p k m w) (hx : x≤a) (hy : a+j≤x+y) :
    Twin x y p k m w := fun i hi hk => h i (by omega) hk
theorem Twin.hull (h : Twin a j p k m w) (hx : x≤a) (hy : a+j≤x+y)
    (hp : x≤p) (hk : p+k≤x+y) : Keeps x y m w := fun i hi => h i (by omega) (by omega)

def leaf (v : ℕ) (u : Node) := part v u.level*u.tail
def atLeaf := op .add (reg 14)
  (op .add (op .mul (op .mul (Prefix.fieldE 0 (reg 0)) (reg 1)) (op .add (reg 9) (lit 1))) (reg 0))
def shiftBits := op .mul (reg 16) (reg 2)

theorem legal (hu : Node.Sound n v u) (he : u.tail*part v u.level ≤ n.sqrt) :
    Legal n (leaf v u) u.level := by
  rw [Nat.mul_comm] at he
  have hp := Prefix.requestLegal (row_cut hu.pos u.level) hu.divides he
  rwa [part_degree hu.pos hu.depth] at hp

theorem atLeaf_ok (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (hu : Node.Sound n v u) (he : u.tail*part v u.level ≤ n.sqrt) (q : ℕ)
    (ha : s 2 = a) (ho : a+capacity n ≤ B) :
    Runs m (inside s n D p q u) B 20 (location a n (leaf v u) u.level) atLeaf := by
  let r := inside s n D p q u
  have hn := h.n_le
  have hh := (legal hu he).inside
  unfold Prefix.key at hh
  obtain ⟨hi,hc,_⟩ := hu.bounds h.large h.reg.le
  have I := slot_ok m 0 (s:=r) (x:=u.level) rfl (by omega : u.level≤B)
  have C := slot_ok m 1 (s:=r) (x:=u.tail) rfl (by omega : u.tail≤B)
  have A := slot_ok m 14 (s:=r) ha (by omega : a≤B)
  have N := slot_ok m 9 (s:=r) (x:=n) rfl (by omega : n≤B)
  have P := (h.asPage hp).product rfl I hu.depth
  have ht := (hu.bound.2.2.trans h.reg.le).trans (by omega : n≤B)
  rw [Nat.mul_comm] at ht
  have M := mul_ok P C ht
  have J := add_ok N (lit_ok _ _ (by omega : 1≤B)) (by omega)
  unfold leaf at hh
  exact (add_ok A (add_ok (mul_ok M J (by omega)) I (by omega)) (by omega)).mono (by omega)

theorem shiftBits_ok (h : Fit n b v D p B) (hu : Node.Sound n v u) (m : Mem) (q : ℕ)
    (he : s 4 = bits n) :
    Runs m (inside s n D p q u) B 3 (bits n*u.shift) shiftBits := by
  have hl : bits n < base n := Nat.lt_two_pow_self
  have ht := h.large.base_le.trans (h.large.table_size.trans (Nat.sqrt_le_self _))
  have hs := (hu.bounds h.large h.reg.le).2.2
  have hr := low h.word
  unfold radix at hr
  have ht' : bits n*u.shift ≤ B := by
    apply le_trans (Nat.mul_le_mul (hl.le.trans ht) hs)
    apply le_trans _ h.word
    exact (show n*(3*n) ≤ (n+2)^3 by nlinarith [Nat.zero_le (n^3)]).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 6))
  have X := slot_ok m 16 (s:=inside s n D p q u) he (by omega : bits n ≤ B)
  exact mul_ok X (slot_ok _ 2 rfl (by omega : u.shift ≤ B)) ht'

end BSV2.RAM.Packets
