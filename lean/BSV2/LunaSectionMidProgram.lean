import BSV2.LunaSectionMidBounds

/-! A fixed RAM expression for the midpoint label. Slots 0 through 4
hold N, S, x, floor(log₂ x), and the table base, respectively. -/
namespace BSV2.RAM.Lookup
open Expr Grid

def midAE : Expr :=
  let n := reg 2
  let x := reg 4
  let t := reg 1
  let q := reg 0
  let a := reg 6
  let rem := op .sub (op .mul n x) (op .mul q t)
  let cube := op .mul (op .mul n n) n
  op .add (load (op .add a (op .sub q n)))
    (op .div (op .mul cube rem) (op .mul q t))

def midAfterE : Expr :=
  let scale := op .mul (lit 16) (reg 3)
  op .add (op .mul scale (reg 5))
    (op .div (op .mul scale midAE) (load (op .add (reg 6) (reg 2))))

def midRawE : Expr :=
  .save (op .shl (lit 1) (reg 3))
    (.save (op .div (op .mul (reg 1) (reg 3)) (reg 0)) midAfterE)

theorem mid_raw_ok {N S x a B : ℕ} {m s : Mem} (hN : 4 ≤ N)
    (hS : S ≤ N^2) (hx : 0 < x) (hxN : x < N^4)
    (ha : a+N+1 ≤ B) (hB : (N+2)^20 ≤ B) (hD : 0 < midpointSum N (2*N))
    (ht : ArrayAt m a (N+1) (fun r => midpointSum N (N+r)))
    (hn : s 0 = N) (hs : s 1 = S) (hx' : s 2 = x)
    (hk : s 3 = Nat.log 2 x) (ha' : s 4 = a) :
    Runs m s B 120 (midpointRaw midpointSum N S x) midRawE := by
  have h := mid_bounds hN hS hx hxN ha hB hD
  let k := Nat.log 2 x
  let t := 2^k
  let q := slot N x
  let u := push s t
  let v := push u q
  have hq : N ≤ q ∧ q < 2*N := slot_range (by omega) hx
  have h1 : 1 ≤ B := by have := h.n; omega
  have h16 : 16 ≤ B := by
    have := hB
    have hh : 16 ≤ (N+2)^20 := by
      calc
        16 = 2^4 := by decide
        _ ≤ (N+2)^4 := Nat.pow_le_pow_left (by omega) _
        _ ≤ (N+2)^20 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have k0 := slot_ok m 3 hk h.k
  have rt : Runs m s B 3 t (op .shl (lit 1) (reg 3)) := by
    have hh := op_ok .shl (lit_ok m s h1) k0
      (show (Op.shl).run 1 (Nat.log 2 x) ≤ B by
        simpa only [Op.run,Nat.shiftLeft_eq,one_mul] using h.t)
    simpa only [Op.run,Op.time,Nat.shiftLeft_eq,one_mul] using hh
  have nu := slot_ok m 1 (s:=u) (show u 1 = N from hn) h.n
  have xu := slot_ok m 3 (s:=u) (show u 3 = x from hx') h.xBound
  have tu := slot_ok m 0 (s:=u) (show u 0 = t from rfl) h.t
  have rq : Runs m u B 5 q (op .div (op .mul (reg 1) (reg 3)) (reg 0)) :=
    div_ok (mul_ok nu xu h.nx) tu (by dsimp [t,k]; positivity)
  have nv := slot_ok m 2 (s:=v) (show v 2 = N from hn) h.n
  have sv := slot_ok m 3 (s:=v) (show v 3 = S from hs) h.s
  have xv := slot_ok m 4 (s:=v) (show v 4 = x from hx') h.xBound
  have kv := slot_ok m 5 (s:=v) (show v 5 = k from hk) h.k
  have av := slot_ok m 6 (s:=v) (show v 6 = a from ha') (show a ≤ B by omega)
  have qv := slot_ok m 0 (s:=v) (show v 0 = q from rfl)
    ((Nat.div_le_self (N*x) t).trans h.nx)
  have tv := slot_ok m 1 (s:=v) (show v 1 = t from rfl) h.t
  have read : Runs m v B 7 (midpointSum N q)
      (load (op .add (reg 6) (op .sub (reg 0) (reg 2)))) := by
    have adr := add_ok av (sub_ok qv nv) h.addr
    have he := ht (q-N) (by omega)
    change m (a+(q-N)) = midpointSum N (N+(q-N)) at he
    rw [show N+(q-N)=q by omega] at he
    exact read_ok adr he h.val
  have cube := mul_ok (mul_ok nv nv (show N*N ≤ B by
    exact (Nat.le_mul_of_pos_right (N*N) (by omega : 0 < N)).trans h.cube)) nv h.cube
  have nx := mul_ok nv xv h.nx
  have qt := mul_ok qv tv h.qt
  have num := mul_ok cube (sub_ok nx qt) h.num
  have cor := div_ok num qt h.den
  rw [show N*N*N=N^3 by ring] at cor
  have ar : Runs m v B 26 (midpointA midpointSum N x) midAE := by
    exact add_ok read cor h.aval
  have sc := mul_ok (lit_ok m v h16) sv h.s16
  have whole := mul_ok sc kv h.sk
  have prod := mul_ok sc ar h.prod
  have top : Runs m v B 4 (midpointSum N (2*N)) (load (op .add (reg 6) (reg 2))) := by
    have he := ht N (Nat.lt_succ_self _)
    change m (a+N) = midpointSum N (N+N) at he
    rw [show N+N=2*N by omega] at he
    exact read_ok (add_ok av nv h.topAddr) he h.top
  have tail : Runs m v B 41 (midpointRaw midpointSum N S x) midAfterE :=
    add_ok whole (div_ok prod top h.topPos) h.result
  exact (save_ok rt (save_ok rq tail)).mono (by decide)

end BSV2.RAM.Lookup