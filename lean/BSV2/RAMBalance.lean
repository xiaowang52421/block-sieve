import BSV2.RAMGridProgram
import BSV2.Balance

/-! One finite expression for the balances 1/d. The denominator may be
a literal (d = 4), or a register computed by a stage-selection program. -/
namespace BSV2.RAM
open Expr Cost
variable {n B i j k d S x y t u : ℕ} {s m : Mem} {a e : Expr}

def roundUp (a e : Expr) := op .div (op .sub (op .add a e) (lit 1)) e

theorem round_up_ok (ha : Runs m s B t x a) (he : Runs m s B u y e)
    (hy : 0 < y) (hb : x+y ≤ B) :
    Runs m s B (t+2*u+5) ((x+y-1)/y) (roundUp a e) := by
  exact (div_ok (sub_ok (add_ok ha he hb) (lit_ok _ _ (by omega : 1 ≤ B))) he hy).mono
    (by omega)

def groupE (i k : ℕ) := op .shl (lit 1) (op .div (floorE i) (reg k))
def balancedE (i j k : ℕ) := save (groupE i k) (roundUp (reg (j+1)) (reg 0))

theorem group_ok (m : Mem) (hn : 0 < n) (hd : 0 < d) (hw : (n+2)^3 ≤ B)
    (hb : d ≤ B) (hi : s i = H n) (hk : s k = d) :
    Runs m s B (8*Nat.log 2 (H n)+28) (groupSize n 1 d) (groupE i k) := by
  have h := (height_le hn).trans (Nat.sqrt_le_self n)
  have := (scale_small hw).2.1
  have f := floor_ok m hi (H_pos n) (by omega : 2*(H n+2) ≤ B)
  have g := (group_le_height n hd (show 1 ≤ d from hd)).trans (show H n ≤ B by omega)
  simp only [groupSize,Cost.shift,Nat.mul_one] at g ⊢
  exact (exp_ok (div_ok f (slot_ok m k hk hb) hd) g).mono (by omega)

theorem balanced_ok (m : Mem) (hn : 0 < n) (hd : 0 < d) (hw : (n+2)^3 ≤ B)
    (hb : d ≤ B) (hi : s i = H n) (hj : s j = n.sqrt) (hk : s k = d) :
    Runs m s B (8*n.sqrt+37) (balanced n 1 d) (balancedE i j k) := by
  have a := group_ok m hn hd hw hb hi hk
  have hg := group_le_height n hd (show 1 ≤ d from hd)
  have hh := height_le hn
  have hm := Nat.sqrt_le_self n
  have := (scale_small hw).2.1
  let v := push s (groupSize n 1 d)
  have x' := slot_ok m (j+1) (s:=v) hj (show n.sqrt ≤ B by omega)
  have y' := slot_ok m 0 (s:=v) (x:=groupSize n 1 d) rfl (show groupSize n 1 d ≤ B by omega)
  have hl := Lookup.log_le (H n)
  exact (save_ok a (round_up_ok x' y' (group_pos ..) (by omega))).mono (by omega)

def widthE (i j : ℕ) := roundUp (op .mul (lit 8) (reg i)) (reg j)

theorem width_ok (m : Mem) (hs : 0 < S) (hu : S ≤ n.sqrt) (hw : (n+2)^3 ≤ B)
    (hi : s i = n) (hj : s j = S) : Runs m s B 10 (width n S) (widthE i j) := by
  have hm := Nat.sqrt_le_self n
  have h : 8+8*n+S ≤ B := by nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]
  have a := mul_ok (lit_ok m s (by omega : 8 ≤ B))
    (slot_ok m i hi (by omega : n ≤ B)) (by omega)
  exact round_up_ok a (slot_ok m j hj (by omega)) hs (by omega)

end BSV2.RAM
