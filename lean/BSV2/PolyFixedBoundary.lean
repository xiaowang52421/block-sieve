import BSV2.PolyFixedRegular
import BSV2.LunaEdgesFixedBoundaryCmd

/-! The degree comparison chooses a pair of wire maps at the two boundaries, including length zero. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.Appendix.Gen.Emit RAM
variable {b l : ℕ} [NeZero b] {X Y : Type}
  {Γ : Gen.Emit.Frame X} {Δ : Gen.Emit.Frame Y} {f : Y → X}
  {U a d i o j W : X → ℕ}

open Poly.Fixed ShortCost

def division (b u d : ℕ) (m : Mem) (x : Fin u → ZMod b) : Fin u ⊕ Fin u → ZMod b :=
  if u ≤ d then Sum.elim (fun _ => 0) x
  else if d = 0 then Sum.elim x (fun _ => 0)
  else paired b u d m x

def Divides (b u : ℕ) (F : Polynomial (ZMod b)) (m : Mem) : Prop :=
  division b u F.natDegree m =
    (fun x => Sum.elim (Poly.quotient F x) (Poly.remainder F x)) ∧
  Feasible (division b u F.natDegree m) (jointLimit u)

variable {u : ℕ} {F : Polynomial (ZMod b)} {z : ZMod b} {m : Mem}

omit [NeZero b] in
theorem easy [Nontrivial (ZMod b)] (hF : F.Monic) (he : ¬(F.natDegree<u ∧ F.natDegree≠0)) :
    Divides b u F m := by
  have aux (eq : division b u F.natDegree m =
      (fun x => Sum.elim (Poly.quotient F x) (Poly.remainder F x)))
      (hf : Feasible (Poly.quotient (u:=u) F) 0 ∧ Feasible (Poly.remainder (u:=u) F) 0) :
      Divides b u F m := by
    refine ⟨eq,?_⟩
    rw [eq]
    exact ((hf.1.fork hf.2).mono (Nat.zero_le _)).congr (fun _ _ => rfl)
  by_cases hs : u ≤ F.natDegree
  · refine aux ?_ (small_cost hF hs)
    funext x
    rw [division,ite_eq_left hs,small_quotient hF hs,small_remainder hF hs]
    rfl
  · have hz : F.natDegree=0 := by omega
    refine aux ?_ (monic_constant_cost hF hz)
    funext x
    rw [division,ite_eq_right hs,ite_eq_left hz,constant_quotient hF hz,constant_remainder hF hz]
    rfl

theorem Prepared.full [Nontrivial (ZMod b)] (h : Prepared l z u F m)
    (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (hF : F.Monic) (hp : 0<F.natDegree) (hd : F.natDegree<u) : Divides b u F m := by
  have he : division b u F.natDegree m = paired b u F.natDegree m := by
    funext x
    simp only [division,not_le.mpr hd,ite_false,Nat.ne_of_gt hp]
  unfold Divides
  rw [he]
  exact h.pair hl hz hF hp hd

theorem jointLimit_le (u : ℕ) : jointLimit u ≤ 2^69*u*(bits u)^34 := by
  have h : u ≤ gateLimit u := (Nat.le_mul_of_pos_left _ (by decide : 0<2^67)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (bits_pos u) 34))
  have he : 2^69*u*(bits u)^34 = 4*gateLimit u := by
    rw [show (2:ℕ)^69 = 4*2^67 by decide, Nat.mul_assoc 4, Nat.mul_assoc 4,gateLimit]
  rw [he,jointLimit]
  omega

end BSV2.Appendix.Product.Tape.Fixed
