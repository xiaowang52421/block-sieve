import BSV2.GenVanderPower

/-! Compute all three streams of base ring coefficients from the row number and the running index. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Seed
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
variable {n m : X → ℕ} {p d s u : ℕ} [hp : Fact p.Prime]
namespace Curve
open Hankel Coding.Chirp
noncomputable section

variable {r : ∀ x, Hankel.Labels (rank p d (n x))}

theorem digits (h : Ready Γ n) (cr : Calc Γ (fun x => (r x).val)) :
    Calc Γ (fun x => (label (r x)).1.val) ∧ Calc Γ (fun x => (label (r x)).2.1.val) ∧
      Calc Γ (fun x => (label (r x)).2.2.val) := by
  have q := (h.rank_size p d).count
  have pos x := rank_pos p d (n x)
  have rem := cr.rem (q.mul q) (fun x => Nat.mul_pos (pos x) (pos x))
  exact ⟨cr.quot (q.mul q) (fun x => Nat.mul_pos (pos x) (pos x)),rem.quot q pos,rem.rem q pos⟩

theorem streams (h : Ready Γ n) (v : Ready Γ m) (cr : Calc Γ (fun x => (r x).val)) :
    Residue Γ (fun x => headCoeff (basis p d (n x)) (rootAt p d _) (r x) (m x)) ∧
    Residue Γ (fun x => bodyCoeff (basis p d (n x)) (rootAt p d _) (r x) (m x)) ∧
    Residue Γ (fun x => endCoeff (basis p d (n x)) (rootAt p d _) (r x) (m x)) := by
  let : Fact (1<p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt⟩
  obtain ⟨c,a,b⟩ := digits (r:=r) h cr
  have x := h.falling p d v
  have y := h.rising p d v
  have T := Elt.gen (h.field p d)
  have q := (h.rank_size p d).small
  have ta := T.pow a (q.mono fun x => (label (r x)).2.1.isLt.le)
  have tb := T.pow b (q.mono fun x => (label (r x)).2.2.isLt.le)
  exact ⟨x.get a (fun x => (label (r x)).2.1.isLt),y.get b (fun x => (label (r x)).2.2.isLt),
    ((ta.mul tb).mul x).get c (fun x => (label (r x)).1.isLt)⟩

end
end Curve

end BSV2.RAM.Gen
