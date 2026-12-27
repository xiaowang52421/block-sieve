import BSV2.RAM

/-! Word operations for the finite machine. Subtraction is truncated. -/
namespace BSV2.RAM.Machine

def wordOp : Op → BitVec w → BitVec w → BitVec w
  | .add, x, y => x+y
  | .sub, x, y => if x<y then 0 else x-y
  | .mul, x, y => x*y
  | .div, x, y => x/y
  | .mod, x, y => x%y
  | .lt, x, y => if x<y then 1 else 0
  | .eq, x, y => if x=y then 1 else 0
  | .min, x, y => if x≤y then x else y
  | .band, x, y => x &&& y
  | .bor, x, y => x ||| y
  | .bxor, x, y => x ^^^ y
  | .shl, x, y => x <<< y.toNat
  | .shr, x, y => x >>> y.toNat

theorem wordOp_toNat (o : Op) (x y : BitVec w)
    (h : o.legal y.toNat = true) (hr : o.run x.toNat y.toNat < 2^w) :
    (wordOp o x y).toNat = o.run x.toNat y.toNat := by
  cases o with
  | add =>
    change (x.toNat + y.toNat) < 2^w at hr
    simpa only [wordOp,Op.run,BitVec.toNat_add] using Nat.mod_eq_of_lt hr
  | sub =>
    by_cases hxy : x<y
    · have hn : x.toNat ≤ y.toNat := (show x.toNat < y.toNat from hxy).le
      simp [wordOp,Op.run,hxy,Nat.sub_eq_zero_of_le hn]
    · have hn : y ≤ x := by
        have hh : ¬ x.toNat < y.toNat := hxy
        change y.toNat ≤ x.toNat
        omega
      simp only [wordOp,Op.run,hxy,ite_false,BitVec.toNat_sub_of_le hn]
  | mul =>
    change (x.toNat * y.toNat) < 2^w at hr
    simpa only [wordOp,Op.run,BitVec.toNat_mul] using Nat.mod_eq_of_lt hr
  | div => exact BitVec.toNat_udiv
  | mod => exact BitVec.toNat_umod
  | lt =>
    by_cases hxy : x<y
    · have hn : x.toNat < y.toNat := hxy
      have h1 : 1 < 2^w := by simpa [Op.run,hn] using hr
      simp only [wordOp,Op.run,hxy,hn,ite_true]
      exact Nat.mod_eq_of_lt h1
    · have hn : ¬ x.toNat < y.toNat := hxy
      simp [wordOp,Op.run,hxy,hn]
  | eq =>
    by_cases hxy : x=y
    · subst y
      have h1 : 1 < 2^w := by simpa [Op.run] using hr
      simp only [wordOp,Op.run,eq_self,ite_true]
      exact Nat.mod_eq_of_lt h1
    · have hn : x.toNat ≠ y.toNat := fun he => hxy (BitVec.eq_of_toNat_eq he)
      simp [wordOp,Op.run,hxy,hn]
  | min =>
    by_cases hxy : x≤y
    · have hn : x.toNat ≤ y.toNat := hxy
      simp [wordOp,Op.run,hxy,min_eq_left hn]
    · have hn : y.toNat ≤ x.toNat := by
        have hh : ¬ x.toNat ≤ y.toNat := hxy
        omega
      simp [wordOp,Op.run,hxy,min_eq_right hn]
  | band => exact BitVec.toNat_and _ _
  | bor => exact BitVec.toNat_or _ _
  | bxor => exact BitVec.toNat_xor _ _
  | shl =>
    change (x.toNat <<< y.toNat) < 2^w at hr
    simpa only [wordOp,Op.run,BitVec.toNat_shiftLeft] using Nat.mod_eq_of_lt hr
  | shr => exact BitVec.toNat_ushiftRight _ _

end BSV2.RAM.Machine


