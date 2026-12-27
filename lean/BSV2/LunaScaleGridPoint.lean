import BSV2.LunaScaleGridTables
import BSV2.GenGridNumber

/-! Visible address tables can be lifted and projected along singleton padding. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit SparseCount Tensor.Padding
variable {A : Type} {Γ : Scope A} {m : A → ℕ} {I : ∀ x, Fin (m x) → Type}
  [∀ x i, Fintype (I x i)] {U : ∀ x, Radix.Letters (I x)}
  {h : Atlas Γ U} {Y : ∀ x, Address (I x)}
  {Z : ∀ x, Address (Axis (I x) : Fin (padded (m x)) → Type)}

theorem padded_point (v : h.Point Y) :
    (paddedAtlas h).Point (fun x => liftPoint (G:=padded (m x)) (Y x)) := by
  intro B Δ f t j cj
  classical
  apply (cj.less (h.count.scope t)).cases
  · intro C Θ g u hp
    let j' (z : C) : Fin (m (f (g z))) := ⟨(j (g z)).val,hp z⟩
    have v' := v (t.trans u) (j:=j') (cj.scope u)
    apply v'.calc.congr
    intro z
    change (U (f (g z)) (j' z) (Y (f (g z)) (j' z))).val =
      (padKeys U (f (g z)) (j (g z))
        (liftPoint (G:=padded (m (f (g z)))) (Y (f (g z))) (j (g z)))).val
    rw [padKeys_old (U:=U) _ _ (hp z)]
    simp only [liftPoint,hp z,↓reduceDIte,Equiv.apply_symm_apply]
    rfl
  · intro C Θ g u hp
    apply (Calc.const 0).congr
    intro z
    change 0 = (padKeys U (f (g z)) (j (g z))
      (liftPoint (G:=padded (m (f (g z)))) (Y (f (g z))) (j (g z)))).val
    exact (padKeys_new (U:=U) _ _ (hp z) _).symm

theorem projected_point (v : (paddedAtlas h).Point Z) :
    h.Point (fun x => lowerPoint (padded_cover (m x)) (Z x)) := by
  intro B Δ f t j cj
  let j' (y : B) : Fin (padded (m (f y))) := Fin.castLE (padded_cover _) (j y)
  have q := v t (j:=j') cj
  apply q.calc.congr
  intro y
  change (padKeys U (f y) (j' y) (Z (f y) (j' y))).val =
    (U (f y) (j y) (lowerPoint (padded_cover _) (Z (f y)) (j y))).val
  rw [padKeys_old (U:=U) _ _ (j y).isLt]
  rfl

end BSV2.RAM.Gen
