import BSV2.LunaReachDirectoryWalk

/-! Find the sibling of the selected path at the requested bit. -/
namespace BSV2.RAM.Directory
open Expr
noncomputable section
variable {d w t T B P n i x : ℕ} {m s : Mem}

def sibling (d : ℕ) : Expr :=
  save (walkE d 1 (reg 0))
    (childE (d+1) (reg 0) (reg 1) (op .sub (lit 1) (bitE (reg 2) (reg 1))))

theorem sibling_ok (R : Room B w t T P) (H : Header d w t s)
    (L : Layout B w t n m) (hn : n ≤ T) (hi : i < w) (hx : x ≤ B)
    (ei : s 0 = i) (ex : s 1 = x) :
    Runs m s P (300*(w+1)) (other w t m x i) (sibling d) := by
  have hw : w ≤ P := by have := R.width; omega
  have hiP : i ≤ P := hi.le.trans hw
  have hxP : x ≤ P := hx.trans R.word
  have hwalk := walk_ok R H L hn hx ex (slot_ok m 0 ei hiP) hi.le
  let v := push s (walk w t m x i)
  have hH : Header (d+1) w t v := H.push _
  have hj : Runs m v P 1 (walk w t m x i) (reg 0) :=
    slot_ok m 0 rfl ((L.walk_le x hi.le).trans (hn.trans R.count))
  have hi' : Runs m v P 1 i (reg 1) := slot_ok m 1 ei hiP
  have hx' : Runs m v P 1 x (reg 2) := slot_ok m 2 ex hxP
  have hb := sub_ok (lit_ok m v (show 1 ≤ P by have := R.four; omega))
    (bitE_ok R hx' hi')
  have hc := childE_ok R hH L hn hj hi' hb (L.walk_le x hi.le) hi
  have hc' : Runs m v P 50 (other w t m x i)
      (childE (d+1) (reg 0) (reg 1) (op .sub (lit 1) (bitE (reg 2) (reg 1)))) :=
    hc.mono (by decide)
  have h := save_ok hwalk hc'
  exact h.mono (by omega)

end
end BSV2.RAM.Directory
