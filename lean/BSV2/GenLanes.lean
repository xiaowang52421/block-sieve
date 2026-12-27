import BSV2.GenAddress

/-! Computing the lane count, including an incomplete last group. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Boundary
variable {A : Type} {Γ : Scope A} {a n l : A → ℕ}

theorem Calc.log2 (ca : Calc Γ a) (ha : Short Γ.toFrame a) :
    Calc Γ (fun x => Nat.log 2 (a x)) := by
  have c := (Calc.const 2).clog (fun _ => by decide) (ca.add (.const 1)) (ha.add (.const 1))
  apply (c.sub (.const 1)).congr
  intro x
  rcases Nat.eq_zero_or_pos (a x) with h|h
  · rw [h]; decide
  rw [log_eq_clog h,Nat.add_sub_cancel]

theorem Calc.lanes {b : ℕ} (hb : 2 ≤ b) (ch : Calc Γ (fun x => H (n x)))
    (hh : Short Γ.toFrame (fun x => H (n x))) :
    Calc Γ (fun x => Boundary.lanes b (H (n x))) := by
  have d := ch.quot (Calc.const (8*slotBits b))
    (fun _ => Nat.mul_pos (by decide) (slot_pos hb))
  have s : Short Γ.toFrame (fun x => H (n x)/(8*slotBits b)) :=
    hh.mono fun _ => Nat.div_le_self ..
  have c := d.log2 s
  have w := ch.wide.mono (g:=fun x => Boundary.lanes b (H (n x)))
    (fun _ => Planes.lanes_height _ _)
  exact ((Calc.const 1).shl c (w.congr fun _ => (one_mul _).symm)).congr fun _ => one_mul _

theorem Calc.chunks (ca : Calc Γ a) (cl : Calc Γ l) (hl : ∀ x, 0<l x) :
    Calc Γ (fun x => Boundary.chunks (a x) (l x)) :=
  ((ca.add cl).sub (.const 1)).quot cl hl

theorem chunks_bound {a l : ℕ} (hl : 0<l) : chunks a l ≤ a := by
  unfold chunks
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hl).mpr
  rw [Nat.succ_mul]
  have := Nat.le_mul_of_pos_right a hl
  omega

end BSV2.RAM.Gen
