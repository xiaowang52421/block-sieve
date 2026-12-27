import BSV2.RAMMasks

/-! Construct an alternating mask by one bounded scan over bit
positions. No mask is supplied by a precomputed table. -/
namespace BSV2.RAM.Tile
open Expr Planes
variable {b L B j r k i u : ℕ} {m s : Mem}

def testBitE (i u : ℕ) := op .mod (op .shr (reg i) (reg u)) (lit 2)

def maskStep (u : ℕ) (f : Bool) :=
  branch (op .eq (testBitE 1 (u+2)) (lit f.toNat))
    (op .bor (reg 0) (op .shl (lit 1) (reg 1))) (reg 0)

def make (b u i : ℕ) (f : Bool) :=
  fold (op .mul (lit b) (reg i)) (lit 0) (maskStep u f)

theorem bit_test (r j : ℕ) (f : Bool) :
    (r >>> j) % 2 = f.toNat ↔ r.testBit j = f := by
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]
  cases f <;> simp

theorem test_ok (m : Mem) (ht : 2 ≤ B) (hi : s i = r) (hr : r ≤ B)
    (hu : s u = j) (hj : j ≤ B) :
    Runs m s B 5 ((r >>> j)%2) (testBitE i u) :=
  mod_ok (right_ok (slot_ok m i hi hr) (slot_ok m u hu hj)) (lit_ok _ _ ht) (by decide)

theorem step_ok (h : Space b L B) (ht : 2 ≤ B) (hu : s u = j) (hj : j ≤ B)
    (m : Mem) (f : Bool) (hr : r < b*L) :
    Runs m (push (push s r) (mask j f r)) B 13 (mask j f (r+1)) (maskStep u f) := by
  let v := push (push s r) (mask j f r)
  have h1 := hr.le.trans h.total
  have h2 := (Nat.pow_le_pow_right (by decide : 0 < 2) hr.le).trans h.fits
  have h3 := (Nat.pow_le_pow_right (by decide : 0 < 2) (show r+1 ≤ b*L from hr)).trans h.fits
  have a := test_ok m ht (s:=v) (i:=1) (u:=u+2) rfl h1 hu hj
  have d := eq_ok a (lit_ok _ _ (show f.toNat ≤ B by cases f <;> simp; omega)) (by omega)
  have x := slot_ok m 0 (s:=v) (x:=mask j f r) rfl ((mask_lt ..).le.trans h2)
  have y := exp_ok (slot_ok m 1 (s:=v) (x:=r) rfl h1) h2
  change Runs m v B 7 (if (r >>> j)%2 = f.toNat then 1 else 0) _ at d
  simp only [bit_test] at d
  have hc := (mask_lt j f (r+1)).le.trans h3
  rw [mask] at hc ⊢
  split
  next he =>
    rw [ite_eq_left he] at hc d
    exact yes_ok d (by decide) (or_ok x y hc) (reg 0)
  next he =>
    rw [ite_eq_right he] at d
    exact (no_ok d (op .bor (reg 0) (op .shl (lit 1) (reg 1))) x).mono (by decide)

theorem make_ok [NeZero b] (h : Space b L B) (ht : 2 ≤ B) (hu : s u = j) (hj : j ≤ B)
    (hi : s i = L) (m : Mem) (f : Bool) :
    Runs m s B (6+b*L*16) (mask j f (b*L)) (make b u i f) := by
  have ha := mul_ok (lit_ok m s h.base) (slot_ok m i hi h.lanes) h.total
  have he := fold_ok ha (lit_ok _ _ (Nat.zero_le _)) h.total (mask j f) rfl
    (fun r hr => step_ok h ht hu hj m f hr)
  exact he.mono (le_of_eq (by ring))

end BSV2.RAM.Tile
