import BSV2.AppendixFill

/-! The same layout serves as Fourier scratch and as the final
four-word RAM tape. Each fixed-size page stores the count in its last
cell, so the caller can obtain it before reading any variable offsets. -/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {K I O : Type} {q p u : ℕ}
  (r : K ≃ Fin q) (c : I ≃ Fin p) (e : O ≃ Fin u)

def field (g : Gate K (I ⊕ ℕ)) (j : ℕ) :=
  if j=0 then (r g.a).val else if j=1 then (r g.b).val else
    if j=2 then Tape.offset c g.left else Tape.offset c g.right

def datum (P : DAG K I O) (span i : ℕ) :=
  if h : i < 4*P.count then
    field r c (P.gate ⟨i/4,by omega⟩) (i%4)
  else if h : i-4*P.count < u then
    Tape.offset c (P.output (e.symm ⟨i-4*P.count,h⟩))
  else if i=span then P.count else 0

structure Stored (P : DAG K I O) (w : Mem) (t span : ℕ) : Prop where
  fit : 4*P.count+u ≤ span
  cells : ArrayAt w t (span+1) (datum r c e P span)

variable {r c e} {P : DAG K I O} {t span a n : ℕ} {m w : Mem}

namespace Stored

theorem count (h : Stored r c e P m t span) : m (t+span)=P.count := by
  have := h.fit
  rw [h.cells _ (Nat.lt_succ_self _),datum,dite_eq_right (by omega),
    dite_eq_right (by omega),ite_eq_left rfl]

theorem gate (h : Stored r c e P m t span) (i : Fin P.count) (j : ℕ) (hj : j<4) :
    m (t+4*i.val+j) = field r c (P.gate i) j := by
  have := h.fit
  have hi := i.isLt
  rw [add_assoc,h.cells _ (by omega),datum,dite_eq_left (by omega)]
  simp only [show (4*i.val+j)/4=i.val by omega,show (4*i.val+j)%4=j by omega,Fin.eta]

theorem output (h : Stored r c e P m t span) (o : O) :
    m (t+4*P.count+(e o).val) = Tape.offset c (P.output o) := by
  have := h.fit
  have ho := (e o).isLt
  rw [add_assoc,h.cells _ (by omega),datum,dite_eq_right (by omega),
    dite_eq_left (by omega)]
  simp only [Nat.add_sub_cancel_left,Fin.eta,Equiv.symm_apply_apply]

theorem left (h : Stored r c e P m t span) (hk : Keeps a n m w) (he : t+(span+1) ≤ a) :
    Stored r c e P w t span := ⟨h.fit,h.cells.left hk he⟩

theorem right (h : Stored r c e P m t span) (hk : Keeps a n m w) (he : a+n ≤ t) :
    Stored r c e P w t span := ⟨h.fit,h.cells.right hk he⟩

end Stored

variable {b : ℕ} [NeZero b] {Q : DAG (ZMod b) I O}

theorem Stored.recorded (h : Stored (digitEquiv b).symm c e Q m t span) :
    Tape.Recorded m t (Tape.lower c Q) := by
  intro i j hj
  rw [h.gate _ _ hj]
  interval_cases j <;> rfl

theorem Stored.refs (h : Stored (digitEquiv b).symm c e Q m t span) :
    Tape.Refs c e Q m (t+4*Q.count) := h.output

end BSV2.Appendix.Gen.Emit
