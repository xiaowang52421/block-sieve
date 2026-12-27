import BSV2.LunaScaleRoot
import BSV2.GenStripMany

/-! Generate the weights for all dyadic scales, including the zero scale.
The latter and every invalid scale have weight zero. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Classical
variable {A : Type} {Γ : Scope A} {m l β i : A → ℕ}

noncomputable def scaleWeight (m l β i : ℕ) :=
  if i ∈ SparseCount.validScales m l β then SparseCount.need l β (2^i) else 0

theorem Detect.sparseValid (cm : Calc Γ m) (cl : Calc Γ l) (cb : Calc Γ β)
    (sm : Short Γ.toFrame m) (sl : Short Γ.toFrame l) (sb : Short Γ.toFrame β)
    (sp : Short Γ.toFrame (fun x => 2^l x)) (hl : ∀ x, 0 < l x) (hb : ∀ x, 0 < β x)
    (ci : Calc Γ i) (hi : ∀ x, i x ≤ l x) :
    Detect Γ (fun x => i x ∈ SparseCount.validScales (m x) (l x) (β x)) := by
  have cp := ci.dyadic sp (fun x => Nat.pow_le_pow_right (by decide : 0 < 2) (hi x))
  have cn := cl.multiplicity cb sb cp hl (fun _ => by positivity)
  have cr := cm.sparseRoot cl cb sm sl hb
  have cq := cm.quot cp (fun _ => by positivity)
  apply ((((Calc.const 0).less ci).and (ci.less (cr.add (.const 1)))).and
    (cq.less cn).neg).congr
  intro x
  rw [SparseCount.mem_validScales]
  omega

theorem Calc.scaleWeight (cm : Calc Γ m) (cl : Calc Γ l) (cb : Calc Γ β)
    (sm : Short Γ.toFrame m) (sl : Short Γ.toFrame l) (sb : Short Γ.toFrame β)
    (sp : Short Γ.toFrame (fun x => 2^l x)) (hl : ∀ x, 0 < l x) (hb : ∀ x, 0 < β x)
    (ci : Calc Γ i) (hi : ∀ x, i x ≤ l x) :
    Calc Γ (fun x => scaleWeight (m x) (l x) (β x) (i x)) := by
  have cp := ci.dyadic sp (fun x => Nat.pow_le_pow_right (by decide : 0 < 2) (hi x))
  have cn := cl.multiplicity cb sb cp hl (fun _ => by positivity)
  apply ((Detect.sparseValid cm cl cb sm sl sb sp hl hb ci hi).ite cn (.const 0)).congr
  intro x
  rfl

theorem strip_scaleWeights (cm : Calc Γ m) (cl : Calc Γ l) (cb : Calc Γ β)
    (sm : Short Γ.toFrame m) (sl : Short Γ.toFrame l) (sb : Short Γ.toFrame β)
    (sp : Short Γ.toFrame (fun x => 2^l x)) (hl : ∀ x, 0 < l x) (hb : ∀ x, 0 < β x) :
    Strip Γ (fun x => l x + 1) (fun x a w =>
      ∀ j : Fin (l x + 1), w (a + j.val) = scaleWeight (m x) (l x) (β x) j.val) := by
  let n x := l x + 1
  let t := Request.into Γ n
  have cn : Calc Γ n := cl.add (.const 1)
  have sn : Short Γ.toFrame n := sl.add (.const 1)
  have cw : Calc (Request.env Γ n) (fun u => scaleWeight (m u.1) (l u.1) (β u.1) u.2.val) :=
    (cm.scope t).scaleWeight (cl.scope t) (cb.scope t) (t.short sm) (t.short sl) (t.short sb)
      (t.short sp) (fun u => hl _) (fun u => hb _) (Request.index (sn.larger Γ.le))
      (fun u => Nat.le_of_lt_succ u.2.isLt)
  have h := Strip.each cn sn (Calc.const 1) (Bound.const 1) (Strip.one cw)
  apply (h.cast (fun x => Nat.mul_one _)).implies
  intro x a w hw j
  simpa only [n,Nat.mul_one] using hw j

end BSV2.RAM.Gen
