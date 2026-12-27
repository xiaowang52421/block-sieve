import BSV2.LunaReachMidBounds
import BSV2.LunaMovesHigh
import BSV2.LunaSectionMidProgram

/-! Read the installed header and evaluate the midpoint label. All temporary
values are saved in the register stack. -/
namespace BSV2.RAM.Lookup
open Expr Grid
variable {m s : Mem} {B d n S x i j l : ℕ}

def midLookupE (i j l : ℕ) : Expr :=
  .save (.load (.reg l))
    (.save (.load (.op .add (.reg (l+1)) (.lit 1)))
      (.save (.load (.op .add (.reg (l+2)) (.lit 2)))
        (.save (.op .add (.reg (l+3)) (.lit 3))
          (.save (.op .add (.reg 0) (.op .add (.reg 1) (.lit 1)))
            (.save (highE 1 3 2 (i+5))
              (.save (.reg 1)
                (.save (.reg 1)
                  (.save (.reg (i+8))
                    (.save (.reg (j+9))
                      (.save (.reg 7) midRawE))))))))))

theorem midLookup_ok (m s : Mem) (_hS : 32 ≤ S) (hS' : S ≤ n.sqrt)
    (hx : 0 < x) (hx' : x ≤ n)
    (hd : d+3+(midSize n+1)+(midSize n+1) ≤ B) (hb : (midSize n+2)^20 ≤ B)
    (h : MidReady m d n) (hi : s i = x) (hj : s j = S) (hl : s l = d) :
    Runs m s B 270 (midpointRaw midpointSum (midSize n) S x) (midLookupE i j l) := by
  let N := midSize n
  let J := midBits n
  let a := d+3
  let z := a+(N+1)
  let k := Nat.log 2 x
  let u1 := push s (H n)
  let u2 := push u1 J
  let u3 := push u2 N
  let u4 := push u3 a
  let u5 := push u4 z
  let u6 := push u5 k
  let u7 := push u6 z
  let u8 := push u7 k
  let u9 := push u8 x
  let u10 := push u9 S
  let u11 := push u10 N
  have hN : 4 ≤ N := midSize_four n
  have hJ : 0 < J := midBits_pos n
  have hpow : N = 2^J := rfl
  have hhN : H n ≤ N := mid_height_le n
  have hjN : J ≤ N := Nat.lt_two_pow_self.le
  have hNB : N ≤ B := by dsimp [N] at *; omega
  have hHB := hhN.trans hNB
  have hJB := hjN.trans hNB
  have hSB : S ≤ B := by
    have h2 : N^2 ≤ (N+2)^20 :=
      (Nat.pow_le_pow_left (by omega : N ≤ N+2) _).trans
        (Nat.pow_le_pow_right (by omega : 0 < N+2) (by decide : 2 ≤ 20))
    exact (mid_scale hS').trans (h2.trans hb)
  have hxN : x < N^4 := hx'.trans_lt (lt_midSize_pow n)
  have h4 : N^4 ≤ B :=
    ((Nat.pow_le_pow_left (by omega : N ≤ N+2) _).trans
      (Nat.pow_le_pow_right (by omega : 0 < N+2) (by decide : 4 ≤ 20))).trans hb
  have hxB := hxN.le.trans h4
  have hzB : z+N+1 ≤ B := by dsimp [z,a,N]; omega
  have haB : a+(N+1) ≤ B := by dsimp [a,N]; omega
  have rd := slot_ok m l hl (show d ≤ B by omega)
  have rH : Runs m s B 2 (H n) (.load (.reg l)) := by
    have hh := load_ok rd (show m d ≤ B by rw [h.height]; exact hHB)
    simpa only [h.height] using hh
  have rJ : Runs m u1 B 5 J (.load (.op .add (.reg (l+1)) (.lit 1))) := by
    have p := slot_ok m (l+1) (s:=u1) (show u1 (l+1) = d from hl) (show d ≤ B by omega)
    have q := add_ok p (lit_ok _ _ (show 1 ≤ B by omega)) (show d+1 ≤ B by omega)
    have hh := load_ok q (show m (d+1) ≤ B by rw [h.bits]; exact hJB)
    simpa only [h.bits] using hh.mono (by decide : 1+(1+1)+1 ≤ 5)
  have rN : Runs m u2 B 5 N (.load (.op .add (.reg (l+2)) (.lit 2))) := by
    have p := slot_ok m (l+2) (s:=u2) (show u2 (l+2) = d from hl) (show d ≤ B by omega)
    have q := add_ok p (lit_ok _ _ (show 2 ≤ B by omega)) (show d+2 ≤ B by omega)
    have hh := load_ok q (show m (d+2) ≤ B by rw [h.size]; exact hNB)
    simpa only [h.size] using hh.mono (by decide : 1+(1+1)+1 ≤ 5)
  have ra : Runs m u3 B 3 a (.op .add (.reg (l+3)) (.lit 3)) := by
    exact add_ok (slot_ok m (l+3) (s:=u3) (show u3 (l+3) = d from hl) (by omega))
      (lit_ok _ _ (by omega : 3 ≤ B)) (by dsimp [a] at *; omega)
  have rz : Runs m u4 B 5 z (.op .add (.reg 0) (.op .add (.reg 1) (.lit 1))) := by
    have p := slot_ok m 0 (s:=u4) (show u4 0 = a from rfl) (show a ≤ B by omega)
    have q := slot_ok m 1 (s:=u4) (show u4 1 = N from rfl) hNB
    exact add_ok p (add_ok q (lit_ok _ _ (by omega : 1 ≤ B)) (by omega))
      (by dsimp [z] at *; omega)
  have rk : Runs m u5 B 100 k (highE 1 3 2 (i+5)) := by
    apply high_ok m u5 hpow hJ hxN (by omega : d+3+(N+1) ≤ B) h4 h.logs
      (show u5 1 = a from rfl) (show u5 3 = J from rfl)
      (show u5 2 = N from rfl) (show u5 (i+5) = x from hi)
  have rz' := slot_ok m 1 (s:=u6) (show u6 1 = z from rfl) (show z ≤ B by omega)
  have rk' := slot_ok m 1 (s:=u7) (show u7 1 = k from rfl)
    ((Nat.log_le_self ..).trans hxB)
  have rx := slot_ok m (i+8) (s:=u8) (show u8 (i+8) = x from hi) hxB
  have rs := slot_ok m (j+9) (s:=u9) (show u9 (j+9) = S from hj) hSB
  have rn := slot_ok m 7 (s:=u10) (show u10 7 = N from rfl) hNB
  have raw : Runs m u11 B 120 (midpointRaw midpointSum N S x) midRawE :=
    mid_raw_ok hN (mid_scale hS') hx hxN hzB hb (mid_den_pos hN) h.mids
      rfl rfl rfl rfl rfl
  have t1 := save_ok rn raw
  have t2 := save_ok rs t1
  have t3 := save_ok rx t2
  have t4 := save_ok rk' t3
  have t5 := save_ok rz' t4
  have t6 := save_ok rk t5
  have t7 := save_ok rz t6
  have t8 := save_ok ra t7
  have t9 := save_ok rN t8
  have t10 := save_ok rJ t9
  unfold midLookupE
  exact (save_ok rH t10).mono (by decide)
end BSV2.RAM.Lookup

