import BSV2.AppendixGateTable
import BSV2.AppendixScriptCode

/-! Expand an entire fixed script. The output table consists only of
ordinary two-input gates; recurrences refer to the same concrete table. -/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K X I O : Type} [CommRing K] [Fintype X] [DecidableEq X] [DecidableEq K]
  {l f v : ℕ}

def chooseRow (q : Batch (Option I) X f) : Batch I X f ⊕ Columns f X :=
  q.1.elim (Sum.inr q.2) (fun i => Sum.inl (i,q.2))

def useGate (s : X ≃ Fin v) (P : DAG K (Plane l f) (Plane l f)) (g : Instr K X l I) :=
  ((expandGate s P g).retain some).post chooseRow

def Script.table (s : X ≃ Fin v) (P : DAG K (Plane l f) (Plane l f)) {I : Type} :
    Script K X l I O → DAG K (Batch I X f) (Batch O X f)
  | .done r => DAG.wire (fun q => getWire (r q.1) q.2)
  | .put g S => (useGate s P g).seq (S.table s P)

theorem table_count (s : X ≃ Fin (Fintype.card X)) (P : DAG K (Plane l f) (Plane l f))
    (S : Script K X l I O) :
    (S.table s P).count ≤ S.calls*((Fintype.card X/l)^f)*P.count + S.size*(Fintype.card X)^f := by
  induction S with
  | done => exact Nat.zero_le _
  | put g S ih =>
    simp only [Script.table,DAG.seq,Script.calls,Script.size]
    exact (Nat.add_le_add (expand_count s P g) ih).trans (by ring_nf; exact le_rfl)

variable [NeZero l]

theorem use_good (F : Phase K l) (s : X ≃ Fin v) {P : DAG K (Plane l f) (Plane l f)}
    (h : P.Good (dft F)) (g : Instr K X l I) :
    (useGate s P g).Good (fun x q => next F f g (row x) q.1 q.2) := by
  refine (((expand_good F s h g).retain some).post chooseRow).congr ?_
  rintro x ⟨(_|i),y⟩ <;> rfl

theorem table_good (F : Phase K l) (s : X ≃ Fin v) {P : DAG K (Plane l f) (Plane l f)}
    (h : P.Good (dft F)) (S : Script K X l I O) :
    (S.table s P).Good (fun x q => S.run F f (row x) q.1 q.2) := by
  induction S with
  | @done I O r =>
    exact (DAG.wire_good (K:=K) (fun q : Batch O X f => getWire (r q.1) q.2)).congr
      fun x q => getWire_eq x (r q.1) q.2
  | put g S ih => exact (use_good F s h g).seq ih

def columnsOrder (l A f : ℕ) :
    Plane l (A*f) ≃ Columns f (Plane l A) :=
  let e : Fin f × Fin A ≃ Fin (A*f) := finProdFinEquiv.trans (finCongr (mul_comm f A))
  ((e.symm.arrowCongr (Equiv.refl _))).trans (Equiv.curry ..)

omit [DecidableEq K] in
theorem columns_chars (F : Phase K l) (A f : ℕ) :
    (power (chars F (Fin A)) f).submatrix (columnsOrder l A f) (columnsOrder l A f) =
      chars F (Fin (A*f)) := by
  let e : Fin f × Fin A ≃ Fin (A*f) := finProdFinEquiv.trans (finCongr (mul_comm f A))
  ext y x
  rw [submatrix_apply,power_apply,chars,chars,of_apply]
  simp only [of_apply,← χ_sum,dot]
  rw [← Equiv.sum_comp e (fun i => y i*x i),Fintype.sum_prod_type]
  rfl

def Template.program (T : Template K l) (P : DAG K (Plane l f) (Plane l f)) :
    DAG K (Fin T.rows × Plane l (T.width*f)) (Fin T.rows × Plane l (T.width*f)) :=
  let e := columnsOrder l T.width f
  ((T.code.table (alphabet l T.width) P).pre
    (fun a => some (a.1,e.symm a.2))).post (fun a => (a.1,e a.2))

theorem program_count (T : Template K l) (P : DAG K (Plane l f) (Plane l f)) :
    (T.program P).count ≤
      T.code.calls*(l^(T.width*f)/l^f)*P.count+T.code.size*l^(T.width*f) := by
  have ht := table_count (alphabet l T.width) P T.code
  let v := Fintype.card (Plane l T.width)
  have hx : v^f=l^(T.width*f) := by rw [show v=l^T.width from plane_card _ _,pow_mul]
  have hp : (v/l)^f ≤ l^(T.width*f)/l^f := by
    rw [Nat.le_div_iff_mul_le (pow_pos (NeZero.pos _) _),← hx,← mul_pow]
    exact Nat.pow_le_pow_left (Nat.div_mul_le_self ..) _
  refine ht.trans ?_
  rw [← hx]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (by rw [hx];exact hp))) le_rfl

theorem program_good (F : Phase K l) {T : Template K l}
    (hT : Implements F T.code (chars F (Fin T.width)))
    {P : DAG K (Plane l f) (Plane l f)} (h : P.Good (dft F)) :
    (T.program P).Good (parallel F T.rows (T.width*f)) := by
  let e := columnsOrder l T.width f
  have he := table_good F (alphabet l T.width) h T.code
  refine ((he.input (fun a => (a.1,e.symm a.2))).post
    (fun a : Fin T.rows × Plane l (T.width*f) => (a.1,e a.2))).congr ?_
  intro x p
  rw [hT]
  have hc := congrFun (submatrix_mulVec_equiv (power (chars F (Fin T.width)) f)
    (row x p.1) e e) p.2
  rw [show e=columnsOrder l T.width f from rfl,columns_chars,chars_mulVec] at hc
  exact hc.symm

end BSV2.Appendix.Gen
