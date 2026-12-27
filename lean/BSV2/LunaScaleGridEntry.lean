import BSV2.LunaScaleGridSchedule
import BSV2.GenTickBasic

/-! Transfer a visible local row along a numbered alphabet equivalence. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A : Type} {Γ : Scope A} {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {I J : A → Type} {D : Book Γ I} {D' : Book Γ J}
  {P : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {R : ∀ x, Tick (AdjoinRoot (Q x)) (J x)} {i : ∀ x, J x}

theorem Entry.reindex (e : ∀ x, J x ≃ I x)
    (hs : ∀ x, D'.size x = D.size x)
    (hn : ∀ x y, D'.num x y = D.num x (e x y))
    (ha : ∀ x, e x ((R x).src (i x)) = (P x).src (e x (i x)))
    (hb : ∀ x, (R x).scale (i x) = (P x).scale (e x (i x)))
    (hc : ∀ x, (R x).combine.get (i x) =
      (((P x).combine.get (e x (i x))).map (e x).symm))
    (v : Entry D E P (fun x => e x (i x))) : Entry D' E R i := by
  refine ⟨?_,v.scale.congr (fun x => (hb x).symm),?_⟩
  · change Calc Γ (fun x => D'.num x ((R x).src (i x)))
    apply v.source.calc.congr
    intro x
    rw [hn,ha]
  · apply v.link.calc.congr
    intro x
    change D.pack x ((P x).combine.get (e x (i x))) = D'.pack x ((R x).combine.get (i x))
    rw [hc]
    cases (P x).combine.get (e x (i x)) with
    | none => exact (hs x).symm
    | some z =>
      change D.num x z = D'.num x ((e x).symm z)
      rw [hn,Equiv.apply_symm_apply]

theorem Entry.idle [Fact (1<b)] (D : Book Γ I) (E : Ext Γ Q) {i : ∀ x, I x}
    (hi : D.Known i) : Entry D E (fun _ => Tick.idle _ _) i :=
  ⟨hi,Elt.one E,.none _⟩

end BSV2.RAM.Gen


