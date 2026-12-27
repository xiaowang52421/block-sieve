import BSV2.RAMSegment
import BSV2.RAMPreamble

/-! Addresses for the two factor arrays. Each interval is independent,
including when they overlap for a small argument. No pass through the
unused padding is performed. -/
namespace BSV2.RAM.Preparation
open Expr Lookup Factors Sieve
variable {d n S B W : ℕ} {m s : Mem}

def bottom (d n : ℕ) := d+total n
def top (d n : ℕ) := bottom d n+span n
def limitAddr (d n : ℕ) := top d n+span n
def amount (n : ℕ) := total n+(span n+span n)
def bitmapBase (d n : ℕ) := primeAt d n

theorem bottom_eq (d n : ℕ) : bottom d n = bitmapBase d n+(n.sqrt+1) := by
  unfold bottom total bitmapBase primeAt
  omega

theorem limit_eq (d n : ℕ) : limitAddr d n = d+amount n := by
  unfold limitAddr top bottom amount
  omega

theorem finish_room (hw : (n+2)^50 ≤ B) : limitAddr (scratch n) n ≤ B := by
  have hm := Nat.sqrt_le_self n
  have h : (n+2)^(9+2) ≤ B :=
    (Nat.pow_le_pow_right (by omega : 0 < n+2) (by decide)).trans hw
  have h' := Nat.mul_le_mul_right ((n+2)^2) (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 9)
  rw [← pow_add] at h'
  unfold limitAddr top bottom total reserved scratch span stride
  nlinarith only [h,h',hm,Nat.zero_le n,Nat.zero_le (n^2)]

def fullRegs (s : Mem) (d n S : ℕ) :=
  let t := push (params s d n S) (bitmapBase d n)
  let w := push (push (push t (bottom d n)) (span n)) (top d n)
  push (push w (width n S)) (n-width n S)
def bitE := op .add (reg 0) (op .add (op .mul (lit 259) (reg 1)) (lit 2))
def spanE (i : ℕ) :=
  op .mul (nextE i) (op .add (op .mul (lit 4) (reg i)) (lit 5))
def openArrays (c : Cmd) : Cmd :=
  .save bitE (.save (op .add (reg 0) (nextE 2))
    (.save (spanE 6) (.save (roots 1 0)
      (.save (widthE 8 6) (.save (op .sub (reg 9) (reg 0)) c)))))

theorem span_ok (m : Mem) {i : ℕ} (hs : s i = n) (hb : span n ≤ B) :
    Runs m s B 9 (span n) (spanE i) := by
  have h : 4*n+5 ≤ B :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans hb
  have a := slot_ok m i hs (by omega : n ≤ B)
  have e := add_ok a (lit_ok _ _ (by omega : 1 ≤ B)) (by omega)
  have x := mul_ok (lit_ok _ _ (by omega : 4 ≤ B)) a (by omega)
  exact mul_ok e (add_ok x (lit_ok _ _ (by omega : 5 ≤ B)) h) hb

theorem open_ok (s : Mem) (hs : 0 < S) (hu : S ≤ n.sqrt) (hw : (n+2)^3 ≤ B)
    (hd : limitAddr d n ≤ B) {w : Mem} {c : Cmd} {t : ℕ}
    (hc : Cmd.Runs m (fullRegs s d n S) B t w c) :
    Cmd.Runs m (params s d n S) B (44+t) w (openArrays c) := by
  let u := params s d n S
  let v := push u (bitmapBase d n)
  let r := push v (bottom d n)
  let z := push r (span n)
  let q := push z (top d n)
  let p := push q (width n S)
  have hp : 0 < n.sqrt := hs.trans_le hu
  have h := (scale_small hw).2.2
  have hi : bottom d n + span n ≤ B := (Nat.le_add_right _ _).trans hd
  have ho := hi
  rw [bottom_eq] at ho
  have hl := ho
  unfold bitmapBase primeAt reserved at hl
  have a := slot_ok m 0 (s:=u) (x:=d) rfl (by omega : d ≤ B)
  have b := slot_ok m 1 (s:=u) (x:=n.sqrt) rfl (by omega : n.sqrt ≤ B)
  have x := mul_ok (lit_ok m u (by omega : 259 ≤ B)) b (by omega)
  have a₁ := add_ok a (add_ok x (lit_ok _ _ (by omega : 2 ≤ B)) (by omega)) (by omega)
  have l := slot_ok m 0 (s:=v) (x:=bitmapBase d n) rfl (by omega : bitmapBase d n ≤ B)
  have k := slot_ok m 2 (s:=v) (x:=n.sqrt) rfl (by omega : n.sqrt ≤ B)
  have a₂ := add_ok l (add_ok k (lit_ok _ _ (by omega : 1 ≤ B)) (by omega)) (by omega)
  rw [← bottom_eq] at a₂
  have a₃ := span_ok m (s:=r) (i:=6) (n:=n) rfl (by omega : span n ≤ B)
  have a₄ := pair_ok m (s:=z) (i:=1) (j:=0) (a:=bottom d n) (b:=span n) rfl rfl hi
  have a₅ := width_ok m (s:=q) (i:=8) (j:=6) hs hu hw rfl rfl
  have a₆ := sub_ok (slot_ok m 9 (s:=p) (x:=n) rfl (by omega : n ≤ B))
    (slot_ok m 0 (s:=p) (x:=width n S) rfl (result_le a₅))
  exact (Cmd.save_ok a₁ (Cmd.save_ok a₂ (Cmd.save_ok a₃ (Cmd.save_ok a₄
    (Cmd.save_ok a₅ (Cmd.save_ok a₆ hc)))))).mono (by omega)

end BSV2.RAM.Preparation
