import BSV2.AppendixJoinLayout

/-! Indexing the last, possibly incomplete, group of rows. Unused
positions are routed to the distinguished zero slot. -/
namespace BSV2.Appendix.Gen.Emit
open Boundary
variable {K X : Type} {Γ : Frame X} {l q : ℕ} [NeZero l] {r : K ≃ Fin q}
  {u d k : X → ℕ}

theorem Quick.chunks {v : X → ℕ} (hv : Quick Γ v) (hu : Quick Γ u) :
    Quick Γ (fun x => Boundary.chunks (v x) (u x)) :=
  ((hv.add hu).sub (.const 1)).div hu

theorem Wire.frontOutput (hu : Quick Γ u) (hv : Quick Γ (fun x => l^k x))
    (h : ∀ x, 1 ≤ u x) :
    Wire Γ (fun x => prodCode (planeOrder l (d x)) (planeOrder l (k x)))
      (fun x => prodCode (Equiv.refl (Fin (chunks (l^d x) (u x))))
        (prodCode (Equiv.refl (Fin (u x))) (planeOrder l (k x))))
      (fun x => Gen.frontOutput (h x)) := by
  intro Y Δ f p i hi
  have hz := hv.scope p
  have hb := hu.scope p
  have hl := (Coded.fst hi hz).num
  have hr := (Coded.snd hi hz).num
  exact (hr.add (hz.mul (hl.mod hb))).add ((hb.mul hz).mul (hl.div hb))

theorem Wire.frontInput (hu : Quick Γ u) (hd : Quick Γ (fun x => l^d x))
    (hv : Quick Γ (fun x => l^k x)) :
    Wire Γ (fun x => prodCode (Equiv.refl (Fin (chunks (l^d x) (u x))))
        (prodCode (Equiv.refl (Fin (u x))) (planeOrder l (k x))))
      (fun x => optCode (prodCode (planeOrder l (d x)) (planeOrder l (k x))))
      (fun x => Gen.frontInput (d x)) := by
  intro Y Δ f p i hi
  have hz := hv.scope p
  have hb := hu.scope p
  have hl := (Coded.fst hi (hb.mul hz)).num
  have hr := Coded.snd hi (hb.mul hz)
  have ha := (Coded.fst hr hz).num
  have hs := (Coded.snd hr hz).num
  have hj : Quick Δ (fun y => u (f y)*(i y).1.val+(i y).2.1.val) := (hb.mul hl).add ha
  unfold Coded
  apply (hj.less (hd.scope p)).casesOn
  · intro Z Ξ g t he
    refine (((hs.add (hz.mul hj)).add (.const 1)).scope t).congr (fun z => ?_)
    dsimp only [Gen.frontInput,unbucket]
    rw [dite_eq_left (he z),Option.map_some]
    change _ = (prodCode _ _ (_, _)).val+1
    rw [prod_val,Equiv.apply_symm_apply]
  · intro Z Ξ g t he
    refine (Quick.const 0).congr (fun z => ?_)
    dsimp only [Gen.frontInput,unbucket]
    rw [dite_eq_right (he z)];rfl

theorem Indexed.padRows (hu : Quick Γ u) (hd : Quick Γ (fun x => l^d x))
    (hv : Quick Γ (fun x => l^k x)) (hw : ∀ x, 1 ≤ u x)
    {Q : ∀ x, DAG K (Fin (u x) × Plane l (k x)) (Fin (u x) × Plane l (k x))}
    (h : Indexed Γ r (fun x => prodCode (Equiv.refl (Fin (u x))) (planeOrder l (k x)))
      (fun x => prodCode (Equiv.refl (Fin (u x))) (planeOrder l (k x))) Q) :
    Indexed Γ r (fun x => prodCode (planeOrder l (d x)) (planeOrder l (k x)))
      (fun x => prodCode (planeOrder l (d x)) (planeOrder l (k x)))
      (fun x => Gen.padRows (hw x) (d x) (Q x)) := by
  have ht := h.tile (fun x => Equiv.refl (Fin (chunks (l^d x) (u x)))) (hd.chunks hu)
  have hm := hd.mul hv
  exact (ht.pre hm (Wire.frontInput hu hd hv)).post hm (Wire.frontOutput hu hv hw)

end BSV2.Appendix.Gen.Emit
