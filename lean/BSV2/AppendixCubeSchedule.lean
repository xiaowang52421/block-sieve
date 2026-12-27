import BSV2.AppendixCubeLoop

/-!
Five-word descriptors, in order [lanes, width, source, destination,
reverse]. Runtime registers are [number of jobs, descriptor base,
scratch, cache]. All fields and addresses are read at their true cost.
An empty schedule does not read a descriptor or the other registers.
-/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM RAM.Tape RAM.Planes Tensor
variable {b k L B a d t n S i j N : ℕ} {m s w : Mem}
  {x : BoolGrid k → V b L}
variable {P : Plan b} {M r : ℕ}
variable {F : Fin M → Job b}
variable {u : ℕ}
open Expr

def Job.field (J : Job b) (i : Fin 5) := ![J.L,J.k,J.src,J.dst,J.reverse.toNat] i

def Descriptors (F : Fin M → Job b) (m : Mem) (u : ℕ) :=
  ∀ i : Fin M, ∀ j : Fin 5, m (u+5*i.val+j.val) = (F i).field j

def listRegs (s : Mem) (M u d t : ℕ) := frame s [M,u,d,t]

def readField (j : Fin 5) : Expr :=
  .load (op .add (op .add (reg 2) (op .mul (lit 5) (reg 0))) (lit j.val))

def fields : List Expr := [reg 3,readField 0,readField 1,reg 4,readField 2,readField 3,readField 4]

def Driver.dispatch (D : Driver) := D.batch fields

theorem Job.field_le [NeZero b] {J : Job b}
    (h : J.valid P B d) (i : Fin 5) : J.field i ≤ B := by
  have hd := (Nat.le_add_right ..).trans h.room
  have hL : J.L ≤ B := Nat.lt_two_pow_self.le.trans h.space.span
  have ha := h.src.trans hd
  have ho := h.dst.trans hd
  have hk := Nat.lt_two_pow_self.le.trans ((Nat.le_add_left ..).trans ha)
  have hh := J.reverse.toNat_le.trans ((Nat.one_le_two_pow (n:=J.k)).trans
    ((Nat.le_add_left ..).trans ha))
  fin_cases i
  · exact hL
  · exact hk
  · exact (Nat.le_add_right ..).trans ha
  · exact (Nat.le_add_right ..).trans ho
  · exact hh

theorem Schedule.readField_ok [NeZero b] (h : Schedule P B d F)
    (s : Mem) (hu : ∀ i, u+5*M ≤ (F i).dst)
    (hm : Descriptors F m u) (i : Fin M) (j : Fin 5) (hw : Frozen P d F i.val m w) :
    Expr.Runs w (push (listRegs s M u d P.base) i.val) B 8 ((F i).field j) (readField j) := by
  let r := push (listRegs s M u d P.base) i.val
  have hi := i.isLt
  have hj := j.isLt
  have hl : 1 ≤ 2^(F i).k := Nat.one_le_two_pow
  have hv := h.valid i
  have hd := (hu i).trans ((Nat.le_add_right ..).trans hv.dst)
  have hb := hd.trans ((Nat.le_add_right ..).trans hv.room)
  have hm' := hw.before hu hd (show u+5*i.val+j.val < u+5*M by omega)
  have h₁ := Expr.slot_ok w 2 (s:=r) (x:=u) rfl (show u ≤ B by omega)
  have h₂ := Expr.slot_ok w 0 (s:=r) (x:=i.val) rfl (show i.val ≤ B by omega)
  have he := add_ok h₁ (mul_ok (lit_ok _ _ (show 5 ≤ B by omega)) h₂ (by omega)) (by omega)
  have ha := add_ok he (lit_ok _ _ (show j.val ≤ B by omega)) (by omega)
  exact Expr.read_ok ha (hm'.trans (hm i j)) (Job.field_le hv j)

theorem Schedule.lookups [NeZero b] (hp : P.Sound) (h : Schedule P B d F)
    (s : Mem) (hu : ∀ i, u+5*M ≤ (F i).dst) (hm : Descriptors F m u) :
    Lookups P B d F m (listRegs s M u d P.base) 49 fields := by
  intro i w hw
  let r := push (listRegs s M u d P.base) i.val
  have hv := h.valid i
  have hd := (Nat.le_add_right ..).trans hv.room
  have ht := hp.header.trans (hv.keep.trans ((Nat.le_add_right ..).trans (hv.dst.trans hd)))
  have get := fun j => h.readField_ok s hu hm i j hw
  have h₁ := Expr.slot_ok w 3 (s:=r) (x:=d) rfl hd
  have h₂ := Expr.slot_ok w 4 (s:=r) (x:=P.base) rfl ht
  exact ⟨49,le_rfl,.cons h₁ (.cons (get 0) (.cons (get 1) (.cons h₂
    (.cons (get 2) (.cons (get 3) (.cons (get 4) .nil))))))⟩

theorem Plan.Sound.dispatch [NeZero b] (hp : P.Sound) (h : Schedule P B d F)
    (s : Mem) (hM : M ≤ B) (hu : ∀ i, u+5*M ≤ (F i).dst)
    (hm : Descriptors F m u) (hr : P.ready m) (hx : ∀ i, (F i).input m) :
    ∃ w, Cmd.Runs m (listRegs s M u d P.base) B (P.batchTime 49 F) w P.driver.dispatch ∧
      Frozen P d F M m w ∧ P.ready w ∧ Descriptors F w u ∧ ∀ i, (F i).output w := by
  obtain ⟨w,hw,hk,hr',ho⟩ := hp.batch h rfl hM hr hx (h.lookups hp s hu hm)
  refine ⟨w,hw,hk,hr',?_,ho⟩
  intro i j
  have hd := (hu i).trans ((Nat.le_add_right ..).trans (h.valid i).dst)
  rw [hk.before hu hd (by have := i.isLt;have := j.isLt;omega)]
  exact hm i j

end BSV2.Appendix.Gen.Emit.Bank
