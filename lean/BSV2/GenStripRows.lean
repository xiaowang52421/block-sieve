import BSV2.GenStrip
import BSV2.GenRows

/-! Replicate a single row generator over a variable number of rows.
The row index is passed into the same compiled body. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A} {n m : A → ℕ}
  {P Q : A → ℕ → Mem → Prop}

namespace Strip

def byRow (R : Request n → ℕ → ℕ) (x : A) (j : ℕ) :=
  if e : j<n x then R ⟨x,⟨j,e⟩⟩ else fun _ => 0

theorem tile {R : Request n → ℕ → ℕ}
    (h : Table (Request.env Γ n) (fun u => m u.1) R) :
    Rows Γ n m (byRow R) := by
  intro B Δ f t i ci hi C Θ g u j cj hj
  have v := Request.call (t.trans u) (j:=fun z => i (g z)) (fun _ => hi _)
  apply (ci.scope u).argument
  apply (h v (cj.scope (Θ.more _)) hj).congr
  intro z
  simp only [byRow,dite_eq_left (hi (g z)),Function.comp_apply,id_eq]

theorem each (cn : Calc Γ n) (sn : Short Γ.toFrame n)
    (cm : Calc Γ m) (sm : Short Γ.toFrame m)
    {R : Request n → ℕ → Mem → Prop}
    (h : Strip (Request.env Γ n) (fun u => m u.1) R) :
    Strip Γ (fun x => n x*m x)
      (fun x a w => ∀ i : Fin (n x), R ⟨x,i⟩ (a+i.val*m x) w) := by
  obtain ⟨F,c,p⟩ := h
  refine ⟨_,⟨cn.mul cm,sn.mul sm,(tile c.atIndex).table cm⟩,?_⟩
  intro x a w hw i
  apply p
  intro j hj
  have le : i.val*m x+j < n x*m x := by
    have e := Nat.mul_le_mul_right (m x) i.isLt
    rw [Nat.succ_mul] at e
    exact (Nat.add_lt_add_left hj _).trans_le e
  have v := hw _ le
  rw [flat_index hj,byRow,dite_eq_left i.isLt,← Nat.add_assoc] at v
  exact v

end Strip

end BSV2.RAM.Gen
