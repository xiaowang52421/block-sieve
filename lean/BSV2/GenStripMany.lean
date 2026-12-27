import BSV2.GenStripRows

/-! Pack records in increasing key order. Any extra columns of a
rectangular stride can be filled without querying invalid letters. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A} {n m : A → ℕ}
  {P Q : A → ℕ → Mem → Prop}

namespace Strip
variable {I : A → Type}

theorem many (D : Book Γ I) (cm : Calc Γ m) (sm : Short Γ.toFrame m)
    (R : ∀ x, I x → ℕ → Mem → Prop)
    (h : ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
      ∀ ⦃i : ∀ y, I (f y)⦄, (D.scope t).Known i →
        Strip Δ (fun y => m (f y)) (fun y => R (f y) (i y))) :
    Strip Γ (fun x => D.size x*m x)
      (fun x a w => ∀ i, R x i (a+D.num x i*m x) w) := by
  let t := Request.into Γ D.size
  let i (u : Request D.size) := (D.key u.1).symm u.2
  have e : (D.scope t).Known i := (D.scope t).decode
    (Request.index D.count.wide) (fun u => u.2.isLt)
  have p := each D.count D.short cm sm
    (R:=fun u => R u.1 (i u)) (h t e)
  apply p.implies
  intro x a w hw j
  have z := hw (D.key x j)
  change R x ((D.key x).symm (D.key x j)) _ w at z
  rwa [Equiv.symm_apply_apply] at z

theorem widen (h : Strip Γ n P) (cn : Calc Γ n) (cm : Calc Γ m)
    (sm : Short Γ.toFrame m) (le : ∀ x, n x≤m x) : Strip Γ m P :=
  ((h.append (pad (cm.sub cn) (sm.mono fun _ => Nat.sub_le ..))).cast
    (fun x => Nat.add_sub_of_le (le x))).implies (fun _ _ _ v => v.1)

end Strip

end BSV2.RAM.Gen
