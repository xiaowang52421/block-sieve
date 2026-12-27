import BSV2.AppendixCubeMove

/-! Runtime dispatch of direction. Source and destination may overlap,
including an in-place application. Scratch is reused between calls.
The result is obtained by the driver's own measured expression. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM RAM.Tape RAM.Planes Tensor
variable {b k L B a d t n S i j N : ℕ} {m s w : Mem}
  {x : BoolGrid k → V b L}
variable {p : Bool} {o : ℕ} {P : Plan b}
open Expr

def sendRegs (s : Mem) (d L k t a o : ℕ) (p : Bool) := frame s [d,L,k,t,a,o,p.toNat]

def coreArgs : List Expr := [reg 0,reg 1,reg 2,reg 3]
def inputArgs : List Expr := [reg 0,axisExpr,reg 4,reg 6]
def outputArgs (D : Driver) : List Expr :=
  [reg 5,axisExpr,applyExpr coreArgs D.result,reg 6]

def Driver.send (D : Driver) : Cmd :=
  .seq (.call inputArgs move) (.seq (.call coreArgs D.code) (.call (outputArgs D) move))

def Plan.sendTime (P : Plan b) (k : ℕ) := P.time k + 156 + 2^k*38

structure Request (P : Plan b) (B d L k a o : ℕ) : Prop where
  space : Planes.Space b L B
  two : 2 ≤ B
  level : k ≤ P.cap
  src : a+2^k ≤ d
  dst : o+2^k ≤ d
  keep : P.stop ≤ o
  room : d+P.area k ≤ B

theorem Request.args [NeZero b] (hp : P.Sound) (h : Request P B d L k a o)
    (s m : Mem) (p : Bool) :
    let u := sendRegs s d L k P.base a o p
    Args m u B 10 [d,2^k,a,p.toNat] inputArgs ∧
    Args m u B 8 [d,L,k,P.base] coreArgs ∧
    ∀ r, Expr.Runs m (runRegs u P.base k L d) B 114 r P.driver.result →
      Args m u B 131 [o,2^k,r,p.toNat] (outputArgs P.driver) := by
  let u := sendRegs s d L k P.base a o p
  have h2 : 1 ≤ 2^k := Nat.one_le_two_pow
  have hd := (Nat.le_add_right ..).trans h.room
  have hn := (Nat.le_add_left ..).trans (h.src.trans hd)
  have hk := Expr.slot_ok m 2 (s:=u) (x:=k) rfl (Nat.lt_two_pow_self.le.trans hn)
  have he := pow2_ok hk hn
  have hr := Expr.slot_ok m 0 (s:=u) (x:=d) rfl hd
  have ht := Expr.slot_ok m 3 (s:=u) (x:=P.base) rfl
    (hp.header.trans (h.keep.trans ((Nat.le_add_right ..).trans (h.dst.trans hd))))
  have ha := Expr.slot_ok m 4 (s:=u) (x:=a) rfl ((Nat.le_add_right ..).trans (h.src.trans hd))
  have ho := Expr.slot_ok m 5 (s:=u) (x:=o) rfl ((Nat.le_add_right ..).trans (h.dst.trans hd))
  have hL := Expr.slot_ok m 1 (s:=u) (x:=L) rfl (Nat.lt_two_pow_self.le.trans h.space.span)
  have hf := Expr.slot_ok m 6 (s:=u) (x:=p.toNat) rfl
    (show p.toNat ≤ B by cases p <;> simp;omega)
  have hc : Args m u B 8 [d,L,k,P.base] coreArgs :=
    .cons hr (.cons hL (.cons hk (.cons ht .nil)))
  exact ⟨.cons hr (.cons he (.cons ha (.cons hf .nil))),hc,
    fun r hx => .cons ho (.cons he (.cons (applyExpr_ok hc hx) (.cons hf .nil)))⟩

theorem Plan.Sound.send [NeZero b] (hp : P.Sound) (h : Request P B d L k a o)
    (s : Mem) (p : Bool) (hr : P.ready m) (hx : Loaded (cubeCode k) m a x) :
    ∃ v w, Cmd.Runs m (sendRegs s d L k P.base a o p) B (P.sendTime k) w P.driver.send ∧
      Keeps d (P.area k) m v ∧ Keeps o (2^k) v w ∧ P.ready w ∧
      Loaded (cubeCode k) w o (turn p x) := by
  let u := sendRegs s d L k P.base a o p
  have ha := h.src
  have ho := h.dst
  have ht := h.keep
  have hd := h.room
  have hsize := hp.size k
  have h2 : 1 ≤ 2^k := Nat.one_le_two_pow
  obtain ⟨w₁,hw₁,hk₁,hx₁⟩ := move_ok u p h.space (d:=d) (by omega) (by omega) (Or.inl ha) hx
  have hr₁ := hp.stable hr hk₁ (by omega)
  obtain ⟨v,r,hv,hk₂,he,hdr,hrd,hx₂⟩ := hp.run u hr₁ h.level h.space h.two
    (by omega) h.room hx₁
  obtain ⟨w,hw,hk₃,hx₃⟩ := move_ok u p h.space (d:=o) (by omega) (by omega)
    (Or.inr (ho.trans hdr)) hx₂
  have h₁ := Cmd.call_ok (h.args hp s m p).1 hw₁
  have h₂ := Cmd.call_ok (h.args hp s w₁ p).2.1 hv
  have h₃ := Cmd.call_ok ((h.args hp s v p).2.2 _ he) hw
  have hk := (hk₁.subset le_rfl (Nat.add_le_add_left hsize d)).trans hk₂
  exact ⟨v,w,(Cmd.seq_ok h₁ (Cmd.seq_ok h₂ h₃)).mono (by unfold sendTime;omega),
    hk,hk₃,hp.stable (hp.stable hr hk (by omega)) hk₃ ht,hx₃⟩

end BSV2.Appendix.Gen.Emit.Bank
