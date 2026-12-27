import BSV2.LunaScaleDirectoryRecord
import BSV2.LunaReachDirectoryWalk

/-! Reading the old sibling link at a given depth. The current index is
in slot zero and the inserted key is in slot two. -/
namespace BSV2.RAM.Directory
open Trace Expr
noncomputable section
variable {B w t T P d n x i : ℕ} {m s : Mem}

def otherE (d : ℕ) : Expr :=
  save (walkE d 2 (reg 0))
    (childE (d+1) (reg 0) (reg 1) (op .sub (lit 1) (bitE (reg 3) (reg 1))))

theorem otherE_ok (R : Room B w t T P) (H : Header d w t s)
    (L : Layout B w t n m) (hn : n ≤ T) (hx : x ≤ B)
    (ex : s 2 = x) (ei : s 0 = i) (hi : i < w) :
    Runs m s P (100*(i+1)+44) (other w t m x i) (otherE d) := by
  have hp := R.four
  have hw := R.width
  have hiP : i ≤ P := by omega
  have hxP := hx.trans R.word
  have h0 := slot_ok m 0 ei hiP
  have hwalk := walk_ok R H L hn hx ex h0 hi.le
  let a := walk w t m x i
  let u := push s a
  have H' : Header (d+1) w t u := ⟨H.width,H.base⟩
  have ha := slot_ok m 0 (s:=u) (show u 0 = a from rfl)
    ((L.walk_le x hi.le).trans (hn.trans R.count))
  have hb := slot_ok m 1 (s:=u) (show u 1 = i from ei) hiP
  have hc := slot_ok m 3 (s:=u) (show u 3 = x from ex) hxP
  have hd := sub_ok (lit_ok m u (show 1 ≤ P by omega)) (bitE_ok R hc hb)
  have he := childE_ok R H' L hn ha hb hd (L.walk_le x hi.le) hi
  exact (save_ok hwalk he).mono (by omega)

end
end BSV2.RAM.Directory
