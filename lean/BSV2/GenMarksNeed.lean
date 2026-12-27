import BSV2.GenMarksActive
import BSV2.SparseCountAssign

/-! Compute the integer square root and interpolation multiplicity by bounded comparisons. This includes the zero quotient case. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Grid.Clock Grid.Clock.Mirror Sync Tensor SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {m n : A → ℕ} {J : A → Type} {D : Book Γ J}
  {i : ∀ x, J x} {M : ∀ x, Match (J x)}

variable {w : A → ℕ → ℤ} {a r j l : A → ℕ} {neg : A → Bool}
variable {β : A → ℕ}

theorem sqrt_locate (k : ℕ) :
    Seed.locate k (fun j => k < (j+1)*(j+1)) = k.sqrt := by
  let P j := k < (j+1)*(j+1)
  have h := Seed.locate_bound k P
  apply le_antisymm
  · rcases (Nat.sqrt_le_self k).eq_or_lt with e|e
    · exact h.trans_eq e.symm
    exact Seed.locate_le e (Nat.sqrt_lt.mp (Nat.lt_succ_self _))
  rcases h.eq_or_lt with e|e
  · exact (Nat.sqrt_le_self k).trans_eq e.symm
  exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (Seed.locate_lt e))

theorem Calc.squareRoot (c : Calc Γ m) (sm : Short Γ.toFrame m) :
    Calc Γ (fun x => (m x).sqrt) := by
  apply Calc.congr (c.locate (P:=fun x j => m x < (j+1)*(j+1)) sm ?_) (fun x => sqrt_locate _)
  intro B Δ f t i ci _
  exact (c.scope t).less ((ci.add (.const 1)).mul (ci.add (.const 1)))

theorem Calc.multiplicity (cl : Calc Γ l) (cb : Calc Γ β) (sb : Short Γ.toFrame β)
    (cr : Calc Γ r) (hl : ∀ x, 0<l x) (hr : ∀ x, 0<r x) :
    Calc Γ (fun x => SparseCount.need (l x) (β x) (r x)) := by
  have q := ((cb.pow 2).sub (.const 1)).quot
    (((Calc.const ((8*64)^2)).mul (cl.pow 3)).mul cr)
    (fun x => by have := hl x; have := hr x; positivity)
  exact (Calc.const 1).add (q.squareRoot ((sb.mul sb).mono (fun x =>
    (Nat.div_le_self ..).trans ((Nat.sub_le ..).trans_eq (sq _)))))

end BSV2.RAM.Gen
