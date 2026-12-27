import BSV2.GenGroupAll
import BSV2.GenGroupProduct

/-! Uniformly generate every short group from individual prime
transforms. Only the component selected by the requested clock is queried. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}

namespace Bundle

theorem tensor [Fact (1<b)] (D : Book Γ I) (M : ∀ x, Moduli (I x) (N x))
    (c : Calc Γ N) (s : Short Γ.toFrame N) (L : Axes M Q)
    (ht : ∀ x, 3≤Fintype.card (I x) ∧ Fintype.card (I x)≤6)
    (cn : Calc Γ n) (hn : ∀ x, 0<n x)
    (h : let t := Request.into Γ D.size
         let q := fun u : Request D.size => (M u.1).q (D.nextKey u)
         ∃ (cq : Calc (Request.env Γ D.size) q)
           (sq : Short (Request.env Γ D.size).toFrame q),
             Room (Book.fin cq sq) (E.scope t) (fun u => n u.1) (fun u => 16*q u)
               (fun u => (L u.1 (D.nextKey u)).mulVec)) :
    Tape (letters M c s) E (fun x => 186*n x)
      (fun x => (axisProduct (L x) univ).mulVec) := by
  let t := Request.into Γ D.size
  obtain ⟨cq,sq,hq⟩ := h
  have z := step (E:=E.scope t) (I:=fun u : Request D.size => I u.1)
    (fun u => M u.1) (c.scope t) (t.short s) (fun u => L u.1) D.nextKey cq sq
    (fun u => (ht u.1).1) (cn.scope t) (fun u => hn u.1) hq
  have cc := (Calc.const 31).mul cn
  apply (all D M c s L cc (fun x => Nat.mul_pos (by decide) (hn x)) z).grow _
    (D.count.mul cc)
  intro x
  have hs := (D.card x).symm.trans_le (ht x).2
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right 31 hs).trans (by decide))

end Bundle

end BSV2.RAM.Gen
