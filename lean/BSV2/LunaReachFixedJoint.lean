import BSV2.Monic

/-! Joint linear circuit for the quotient and remainder of a monic divisor. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2 BSV2.Poly
variable {R : Type} [CommRing R] {u : ℕ}

def address (u d : ℕ) (i : Fin u) : Option (Fin (2*u)) :=
  if _h : i.val < u-d then some ⟨u-1-d-i.val,by omega⟩ else none

def divForm (d : ℕ) (L1 : (Fin u → R) → Fin (2*u) → R) (x : Fin u → R) :=
  wires (address u d) (L1 (Poly.reversed x))

def modForm (d : ℕ) (L1 L2 : (Fin u → R) → Fin (2*u) → R)
    (x : Fin u → R) (i : Fin u) :=
  x i - L2 (divForm d L1 x) ⟨i.val,by omega⟩

def jointForm (d : ℕ) (L1 L2 : (Fin u → R) → Fin (2*u) → R) (x : Fin u → R) :=
  Sum.elim (divForm d L1 x) (modForm d L1 L2 x)

theorem divForm_cost {L1 : (Fin u → R) → Fin (2*u) → R}
    (d : ℕ) (h1 : Feasible L1 k1) : Feasible (divForm d L1) k1 := by
  have h := h1.input (fun i : Fin u => (⟨u-1-i.val,by omega⟩ : Fin u))
  have h' := h.seq (Feasible.copy (R:=R) (address u d))
  exact (h'.mono (by omega)).congr (fun _ _ => rfl)

theorem modForm_cost {L1 L2 : (Fin u → R) → Fin (2*u) → R}
    (d : ℕ) (h1 : Feasible L1 k1) (h2 : Feasible L2 k2) :
    Feasible (modForm d L1 L2) (k1+k2+u) := by
  have h := ((divForm_cost d h1).seq h2).post
    (fun i : Fin u => (⟨i.val,by omega⟩ : Fin (2*u)))
  have h' := (Feasible.permute (R:=R) (id : Fin u → Fin u)).combine h
    (fun _ => 1) (fun _ => -1)
  refine (h'.mono (by simp)).congr ?_
  intro x i
  simp only [id_eq,one_mul,neg_mul,← sub_eq_add_neg]
  rfl

theorem jointForm_cost {L1 L2 : (Fin u → R) → Fin (2*u) → R}
    (d : ℕ) (h1 : Feasible L1 k1) (h2 : Feasible L2 k2) :
    Feasible (jointForm d L1 L2) (2*k1+k2+u) := by
  have h := (divForm_cost d h1).fork (modForm_cost d h1 h2)
  exact (h.mono (by omega)).congr (fun _ _ => rfl)

end BSV2.Appendix.Product.Tape.Fixed
