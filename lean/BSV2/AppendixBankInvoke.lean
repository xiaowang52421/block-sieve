import BSV2.AppendixBankFill

/-!
The stage from the joint registry and the cap are the caller's only
certificate-related registers. The component code, width limit and
table offsets are computed at runtime.
-/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n N : ℕ} {A : Machines b}
  {s m w : Mem} {q : Part b}

theorem part_ne (q : Part b) : NeZero (Part.modulus q) :=
  ⟨by have := (Part.prime q).pos;unfold Part.modulus;positivity⟩

attribute [local instance] part_ne

abbrev Component (A : Machines b) (q : Part b) := Compiler (A q)

abbrev Installed (A : Machines b) (q : Part b) (j t v N : ℕ) (m : Mem) :=
  Book (A q) j t v (Nat.log 2 N) m

def params (s : Mem) (t v N : ℕ) := frame s [N,v,t]

variable (D : Suite A) (C : Component A q)

structure Enough (B t v N : ℕ) : Prop where
  positive : 0 < N
  floor : 2*(N+2) ≤ B
  ends : t+size v (Nat.log 2 N) ≤ B
  words : ceiling t v (Nat.log 2 N) C.degree ≤ B

def invoke : Cmd :=
  .call [(D.test q).search 2 0,floorE 1,.reg 2,.reg 3] C.fill

def invokeTime (v K : ℕ) : ℕ :=
  (D.test q).searchTime v + 8*K + 30 + duration v K C.degree

theorem invoke_ok (m s : Mem) (hj : 3 ≤ j) (hv : D.registry.spent j ≤ v)
    (hr : room v ≤ B) (hl : D.largest ≤ B) (hb : Enough C B t v N) :
    ∃ w, Cmd.Runs m (push (params s t v N) j) B (invokeTime D C v (Nat.log 2 N)) w
        (invoke D C) ∧
      Keeps t (size v (Nat.log 2 N)) m w ∧ Installed A q j t v N w := by
  let u := push (params s t v N) j
  have rc := D.selected_code (m:=m) (s:=u) (credit:=2) (stageSlot:=0)
    (show u 2=v from rfl) (show u 0=j from rfl) hr hl hv q
  have rk := floor_ok m (s:=u) (i:=1) (show u 1=N from rfl) hb.positive hb.floor
  have rv := Expr.slot_ok (s:=u) m 2 (x:=v) rfl
    ((Nat.le_succ v).trans (room_one hr))
  have rt := Expr.slot_ok (s:=u) m 3 (x:=t) rfl ((Nat.le_add_right ..).trans hb.ends)
  obtain ⟨w,hc,hk,hp⟩ := C.fill_ok u m hj
    ((D.registry.fee_le q _).trans hv) hb.ends hb.words
  exact ⟨w,(Cmd.call_ok (.cons rc (.cons rk (.cons rv (.cons rt .nil)))) hc).mono
    (by unfold invokeTime;omega),hk,hp⟩

def prepare : Cmd := .save (D.selector 1) (.branch (.reg 0) (invoke D C) .skip)

def time (v K : ℕ) := D.certificateTime q v + 8*K + duration v K C.degree + 36

theorem invokeTime_bound (v K : ℕ) : D.time v+3+invokeTime D C v K ≤ time D C v K := by
  unfold time invokeTime Suite.certificateTime
  omega

end BSV2.Appendix.Gen.Emit.Bank
