import BSV2.AppendixClock
import BSV2.AppendixRegistry

/-! A validation trial also evaluates the conservative kernel fee.
Its observed peak therefore pays for a later use of the generated table.
Only the stage index and the numeric certificate are inputs. -/
namespace BSV2.Appendix.Gen
open RAM Finset

def arguments (j z : ℕ) : Mem := push (push (fun _ => 0) j) z

namespace Calc

def triplePow (n : Calc) : Calc :=
  .fold n (.lit 1) (.op .mul (.var 0) (.lit 3))

theorem triplePow_value (n : Calc) (s : Mem) :
    (triplePow n).value s = 3^(n.value s) := by
  let body := op .mul (.var 0) (.lit 3)
  let t := fun i x => body.eval (push (push s i) x)
  have he (k : ℕ) : (Stamp.iter t (Stamp.atom 1) k).out = 3^k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (Stamp.iter t (Stamp.atom 1) k).out * 3 = _
      rw [ih,pow_succ]
  exact he _

def feeCode : Calc := .op .mul (.lit 62208)
  (.op .add (.op .mul (.lit 2) (.var 0)) (triplePow (.op .mul (.lit 3) (.var 0))))

theorem feeCode_value (j z : ℕ) : feeCode.value (arguments j z) = fee z := by
  change 62208*(2*z+(triplePow (.op .mul (.lit 3) (.var 0))).value (arguments j z)) = _
  rw [triplePow_value]
  rfl

end Calc

variable {R : Type} [CommRing R] {A : Engine R} {j z v B : ℕ}

structure Verifier (A : Engine R) where
  body : Calc
  checks : ∀ j z, body.value (arguments j z) = if Accept A.coding A.phase j z then 1 else 0

namespace Verifier
variable (C : Verifier A)

def trial := Calc.branch Calc.feeCode C.body (.lit 0)

def peak (j z : ℕ) := (C.trial.eval (arguments j z)).peak
def audit (j : ℕ) := (range (A.code j+1)).sup (C.peak j)
def cap (j : ℕ) := max (fee (A.code j)) (C.audit j)

theorem trial_result (j z : ℕ) :
    (C.trial.eval (arguments j z)).out = if Accept A.coding A.phase j z then 1 else 0 := by
  have he : (Calc.feeCode.eval (arguments j z)).out ≠ 0 := by
    change Calc.feeCode.value _ ≠ _
    rw [Calc.feeCode_value]
    exact Nat.ne_zero_of_lt (code_lt_fee z)
  rw [trial,Calc.eval]
  simp only [Stamp.after,ite_eq_right he]
  exact C.checks .. 

theorem fee_le (j z : ℕ) : fee z ≤ C.peak j z := by
  rw [← Calc.feeCode_value j]
  exact (Calc.out_le _ _).trans (le_max_left _ _)

theorem cap_le_iff : C.cap j ≤ v ↔ ∀ z ≤ A.code j, C.peak j z ≤ v := by
  rw [cap,max_le_iff,audit,Finset.sup_le_iff]
  simp only [mem_range,Nat.lt_succ_iff]
  exact ⟨And.right,fun h => ⟨(C.fee_le j _).trans (h _ le_rfl),h⟩⟩

def slots (stage code : ℕ) : Mem := push (push (fun _ => 0) (stage+1)) (code+1)

def inspect (credit stage code : ℕ) : Expr :=
  .save (.lit 0) (C.trial.translate (credit+1) (slots stage code))

def inspectTime (v : ℕ) := C.trial.clock v + 2

def checked (v j z : ℕ) :=
  if C.peak j z ≤ v then (if Accept A.coding A.phase j z then 1 else 0) else v+1

theorem inspect_ok {m s : Mem} {credit stage code : ℕ} (hc : s credit=v)
    (hj : s stage=j) (hz : s code=z) (hr : room v ≤ B) (hl : C.trial.largest ≤ B)
    (h1 : j ≤ v) (h2 : z ≤ v) :
    Expr.Runs m s B (C.inspectTime v) (C.checked v j z) (C.inspect credit stage code) := by
  have hv := room_one hr
  have he : Calc.Env (push s 0) (arguments j z) (slots stage code) B := by
    rintro (_|_|i)
    · exact ⟨hz,by change z ≤ B;omega⟩
    · exact ⟨hj,by change j ≤ B;omega⟩
    · exact ⟨rfl,Nat.zero_le _⟩
  have hh := C.trial.translate_ok (m:=m) (cap:=credit+1) hc hr hl he
  rw [Stamp.clip,C.trial_result] at hh
  exact (Expr.save_ok (Expr.lit_ok _ _ (Nat.zero_le _)) hh).mono (by
    unfold inspectTime;omega)

end Verifier
end BSV2.Appendix.Gen
