import BSV2.LunaSelectMidTagExpr
import BSV2.LunaReachMidLookup

/-! The two label expressions share the same resident midpoint tables. -/
namespace BSV2.RAM.Lookup
open Expr Grid
variable {m s : Mem} {B n S x d i j l v : ℕ}

def midInputTagE (i j l : ℕ) : Expr := inputTagE (midLookupE i j l)

def midOutputTagE (i j l v : ℕ) : Expr :=
  outputTagE l j (midLookupE i j l) (midLookupE v j l)

theorem midInputTag_ok (m s : Mem) (hS : 32 ≤ S) (hS' : S ≤ n.sqrt)
    (hx : 0 < x) (hx' : x ≤ n.sqrt)
    (hd : d+3+(midSize n+1)+(midSize n+1) ≤ B) (hb : (midSize n+2)^30 ≤ B)
    (h : MidReady m d n) (hi : s i = x) (hj : s j = S) (hl : s l = d) :
    Runs m s B 274 (inputFrom (midpointRaw midpointSum (midSize n) S) x)
      (midInputTagE i j l) := by
  have hb' : (midSize n+2)^20 ≤ B :=
    (Nat.pow_le_pow_right (by omega) (by decide : 20 ≤ 30)).trans hb
  have hr := midLookup_ok m s hS hS' hx (hx'.trans (Nat.sqrt_le_self _)) hd hb' h hi hj hl
  have hroom := midTag_room hS' hx' hx
  exact inputTagE_ok hr (by omega)

theorem midOutputTag_ok (m s : Mem) (hS : 32 ≤ S) (hS' : S ≤ n.sqrt)
    (hx : 0 < x) (hx' : x ≤ n.sqrt)
    (hd : d+3+(midSize n+1)+(midSize n+1) ≤ B) (hb : (midSize n+2)^30 ≤ B)
    (h : MidReady m d n) (hi : s i = x) (hj : s j = S) (hl : s l = d) (hv : s v = n) :
    Runs m s B 555 (outputFrom n S (midpointRaw midpointSum (midSize n) S) x)
      (midOutputTagE i j l v) := by
  have hn : 0 < n := Nat.sqrt_pos.mp (hx.trans_le hx')
  have hb' : (midSize n+2)^20 ≤ B :=
    (Nat.pow_le_pow_right (by omega) (by decide : 20 ≤ 30)).trans hb
  have rx := midLookup_ok m s hS hS' hx (hx'.trans (Nat.sqrt_le_self _)) hd hb' h hi hj hl
  have rn := midLookup_ok m s hS hS' hn le_rfl hd hb' h hv hj hl
  have hroom := midTag_room hS' hx' hx
  exact outputTagE_ok rx rn hl hj h.height (by omega) (by omega) (hroom.trans hb)

end BSV2.RAM.Lookup
