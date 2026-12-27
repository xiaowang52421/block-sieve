import BSV2.AppendixBank

/-! Explicit calling convention for repeated generation. Each call
receives the code, requested width, cap and output address in registers.
The run and the memory outside the scratch interval are certified for
every prior memory and all contents of unused registers. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n : ℕ} [NeZero b] {A : Engine (ZMod b)}
  {s m w : Mem}
open Expr

def addressExpr (t v K k : Expr) : Expr :=
  op .add t (op .mul k (spaceExpr v K))

theorem addressExpr_ok {T V U W : Expr} {dt dv dK dk : ℕ}
    (ht : Runs m s B dt t T) (hv : Runs m s B dv v V)
    (hK : Runs m s B dK K U) (hk : Runs m s B dk k W)
    (he : k ≤ K) (hb : t+size v K ≤ B) :
    Runs m s B (dt+dv+4*dK+dk+24) (address t v K k) (addressExpr T V U W) := by
  have hl : k*space v K ≤ size v K := Nat.mul_le_mul_right _ (Nat.le_succ_of_le he)
  have h := (room_size v K).1
  have hx := spaceExpr_ok hv hK (by omega)
  exact (add_ok ht (mul_ok hk hx (by omega)) (by omega)).mono (by omega)

def steps (v K d : ℕ) := 2^K*(v+K+2)^d

def ceiling (t v K d : ℕ) := ((t+size v K+2)*(v+K+2)*2^K)^d

def duration (v K d : ℕ) := 5+(K+1)*(steps v K d+41)

def inputs (s : Mem) (t v K z : ℕ) := frame s [z,K,v,t]

namespace Compiler
variable (C : Compiler A)

def step : Cmd :=
  .call [reg 1,reg 0,reg 3,addressExpr (reg 4) (reg 3) (reg 2) (reg 0)] C.body

def fill : Cmd := .repeatN (op .add (reg 1) (lit 1)) C.step

theorem step_ok (s m : Mem) (hj : 3 ≤ j) (hv : fee (A.code j) ≤ v)
    (hk : k ≤ K) (hb : t+size v K ≤ B) (hw : ceiling t v K C.degree ≤ B) :
    ∃ w, Cmd.Runs m (push (inputs s t v K (A.code j)) k) B
        (steps v K C.degree+38) w C.step ∧
      Keeps (address t v K k) (space v k) m w ∧ BoundPage A j t v K k w := by
  let J : Job A := ⟨address t v K k,v,k,j,hj,hv⟩
  obtain ⟨w,hc,he,hp⟩ := C.correct J m (push (inputs s t v K (A.code j)) k)
  have ha := (interval t v hk).2
  have hx : J.words^C.degree ≤ B := by
    refine le_trans ?_ hw
    simp only [Job.words,Job.control,Job.scale,ceiling,J]
    gcongr
    omega
  have hy : J.scale*J.control^C.degree ≤ steps v K C.degree := by
    simp only [Job.control,Job.scale,steps,J]
    gcongr
  let u := push (inputs s t v K (A.code j)) k
  have hl := (room_size v K).2.2
  have hv' := credit_le v K
  have hz := (code_lt_fee _).trans_le hv
  have ra := slot_ok (s:=u) m 4 (x:=t) rfl (show t ≤ B by omega)
  have rv := slot_ok (s:=u) m 3 (x:=v) rfl (show v ≤ B by omega)
  have ru := slot_ok (s:=u) m 2 (x:=K) rfl (show K ≤ B by omega)
  have rk := slot_ok (s:=u) m 0 (x:=k) rfl (show k ≤ B by omega)
  have rz := slot_ok (s:=u) m 1 (x:=A.code j) rfl (show A.code j ≤ B by omega)
  have r := addressExpr_ok ra rv ru rk hk hb
  have e := Cmd.call_ok (.cons rz (.cons rk (.cons rv (.cons r .nil)))) (raisePeak hc hx)
  exact ⟨w,e.mono (by omega),he,hp⟩

end Compiler
end BSV2.Appendix.Gen.Emit.Bank
