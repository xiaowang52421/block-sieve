import BSV2.ShearSource

namespace BSV2.Appendix.Gen.Emit.Bank.UniformShear
open RAM Tensor Expr
variable {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
  {t K k B : ℕ} {s m : Mem}

theorem steps_mono (hk : k ≤ K) : steps U.factor k U.degree ≤ steps U.factor K U.degree := by
  unfold steps
  gcongr

def step : Cmd :=
  .call [reg 1,reg 0,reg 3,addressExpr (reg 4) (reg 3) (reg 2) (reg 0)] U.body

def fill : Cmd := .repeatN (op .add (reg 1) (lit 1)) U.step

theorem step_ok (s m : Mem) (hk : k ≤ K) (hb : t+U.bankWords K ≤ B)
    (hw : ceiling t U.factor K U.degree ≤ B) :
    ∃ w, Cmd.Runs m (push (inputs s t U.factor K U.tag) k) B
      (steps U.factor K U.degree+38) w U.step ∧
      Keeps (address t U.factor K k) (steps U.factor k U.degree) m w ∧
      U.Present t K k w := by
  have hb' : t+size U.factor K ≤ B := by
    unfold bankWords at hb
    omega
  have hi := (interval t U.factor hk).2
  have ha : address t U.factor K k ≤ t+size U.factor K :=
    (Nat.le_add_right ..).trans hi
  have hx : (((address t U.factor K k+2)*(U.factor+k+2)*2^k)^U.degree) ≤ B := by
    refine le_trans ?_ hw
    unfold ceiling
    gcongr
  let q := push (inputs s t U.factor K U.tag) k
  have hl := (room_size U.factor K).2.2
  have hv := credit_le U.factor K
  have ra := RAM.Expr.slot_ok (s:=q) m 4 (x:=t) rfl (show t ≤ B by omega)
  have rv := RAM.Expr.slot_ok (s:=q) m 3 (x:=U.factor) rfl (show U.factor ≤ B by omega)
  have rK := RAM.Expr.slot_ok (s:=q) m 2 (x:=K) rfl (show K ≤ B by omega)
  have rk := RAM.Expr.slot_ok (s:=q) m 0 (x:=k) rfl (show k ≤ B by omega)
  have rz := RAM.Expr.slot_ok (s:=q) m 1 (x:=U.tag) rfl (show U.tag ≤ B by have := U.small; omega)
  have r := addressExpr_ok ra rv rK rk hk hb'
  obtain ⟨w,hc,he,hp⟩ := U.generate (address t U.factor K k) k m q
  have e := Cmd.call_ok (.cons rz (.cons rk (.cons rv (.cons r .nil)))) (raisePeak hc hx)
  exact ⟨w,e.mono (by have := U.steps_mono hk; omega),he,hp⟩

end BSV2.Appendix.Gen.Emit.Bank.UniformShear



