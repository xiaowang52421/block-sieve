import BSV2.DirectoryBasic
import BSV2.RAMArithmetic

/-! Expressions for one directory record and its bit-selected link.
The header occupies two consecutive registers. -/
namespace BSV2.RAM.Directory
open Expr
noncomputable section
variable {d w t T B P n j i b k : ℕ} {m s : Mem}

def blockE (d : ℕ) (j : Expr) : Expr :=
  op .add (op .add (reg (d+1)) (lit 1)) (op .mul j (op .add (reg d) (lit 2)))

def bitE (x i : Expr) : Expr := op .mod (op .shr x i) (lit 2)

def childE (d : ℕ) (j i b : Expr) : Expr :=
  branch (op .eq (bitE (load (blockE d j)) i) b) j
    (load (op .add (op .add (blockE d j) (lit 2)) i))

theorem blockE_ok (R : Room B w t T P) (H : Header d w t s)
    (ha : Runs m s P k j a) (hj : j ≤ T+1) :
    Runs m s P (k+8) (block w t j) (blockE d a) := by
  have hblock := (block_mono w t hj).trans R.space
  have ht : t+1+j*(w+2) ≤ P := hblock
  have ht' : t ≤ P := by omega
  have hw' : w ≤ P := by have := R.width; omega
  have h1 := add_ok (slot_ok m (d+1) H.base ht') (lit_ok m s (show 1 ≤ P by have := R.four; omega))
    (show t+1 ≤ P by omega)
  have h2 := add_ok (slot_ok m d H.width hw') (lit_ok m s (show 2 ≤ P by have := R.four; omega))
    R.width
  have h3 := mul_ok ha h2 (show j*(w+2) ≤ P by omega)
  exact (add_ok h1 h3 ht).mono (by omega)

theorem bitE_ok (R : Room B w t T P) {a e : Expr} {l u x y : ℕ}
    (ha : Runs m s P l x a) (he : Runs m s P u y e) :
    Runs m s P (l+u+3) (bit x y) (bitE a e) := by
  have h : Runs m s P (l+(u+1)) (x >>> y) (op .shr a e) :=
    op_ok .shr ha he ((Nat.shiftRight_le x y).trans (result_le ha))
  exact (mod_ok h (lit_ok m s (show 2 ≤ P by have := R.four; omega))
    (by decide)).mono (by omega)

theorem childE_ok (R : Room B w t T P) (H : Header d w t s)
    (L : Layout B w t n m) (hn : n ≤ T)
    {a e f : Expr} {l u v : ℕ}
    (ha : Runs m s P l j a) (he : Runs m s P u i e) (hf : Runs m s P v b f)
    (hj : j ≤ n) (hi : i < w) :
    Runs m s P (2*l+2*u+v+30) (child w t m j i b) (childE d a e f) := by
  have hj' : j ≤ T+1 := by omega
  have hblock := blockE_ok R H ha hj'
  have hkey := read_ok hblock rfl ((L.key j hj).trans R.word)
  have hbit := bitE_ok R hkey he
  have htest := eq_ok hbit hf (by have := R.four; omega)
  have hend : block w t j + 2 + i ≤ P := by
    have hsucc : block w t j + 2 + i ≤ block w t (j+1) := by
      rw [block_succ]
      omega
    exact hsucc.trans ((block_mono w t (show j+1 ≤ T+1 by omega)).trans R.space)
  have haddr := add_ok (add_ok hblock (lit_ok m s (show 2 ≤ P by have := R.four; omega))
    (show block w t j+2 ≤ P by omega)) he hend
  have hlink := read_ok haddr rfl (((L.link j hj i hi).trans hn).trans R.count)
  unfold child childE
  by_cases h : bit (m (block w t j)) i = b
  · simp only [h,↓reduceIte] at htest ⊢
    exact ((yes_ok htest (by decide) ha _).mono (by omega))
  · simp only [h,↓reduceIte] at htest ⊢
    exact ((no_ok htest _ hlink).mono (by omega))

end
end BSV2.RAM.Directory



