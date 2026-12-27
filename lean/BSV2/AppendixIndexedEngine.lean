import BSV2.AppendixPorts

/-! Querying the selected base-ring table, given the stored pages.
The extension-coordinate block is expanded with constant stride.
No coefficient is obtained by an oracle. -/
namespace BSV2.Appendix.Gen.Emit
open RAM.Tape
variable {R E X : Type} {c d q b : ℕ} {r : E ≃ Fin q} {s : R ≃ Fin b}
  {Γ : Frame X} {I O : X → Type} {n m : X → ℕ}
  {u : ∀ x, I x ≃ Fin (n x)} {v : ∀ x, O x ≃ Fin (m x)}

theorem Indexed.scalarExpand [Fintype E] {P : ∀ x, DAG E (I x) (O x)}
    (h : Indexed Γ r u v P) (H : ScalarBlock R E c d) :
    Indexed Γ s (fun x => prodCode (u x) (Equiv.refl (Fin c)))
      (fun x => prodCode (v x) (Equiv.refl (Fin c))) (fun x => H.expand (P x)) := by
  have hn := h.inputs.mul (.const c)
  refine ⟨hn,h.outputs.mul (.const c),h.count.mul (.const d),?_,?_⟩
  · intro Y Δ f p i hi
    have hk := Coded.unpair (p:=fun y => (P (f y)).count) (i:=i) hi (.const d)
    have hg := h.gate p (i:=fun y => (finProdFinEquiv.symm (i y)).1) hk.1
    have hl := hg.localGate (s:=s) H (j:=fun y => (finProdFinEquiv.symm (i y)).2) hk.2
    exact hl.offset (.const _) (hn.scope p) (hg.sources H (h.inputs.scope p))
      ((Quick.const d).mul hk.1)
  · intro Y Δ f p i hi
    exact (h.output p (Coded.fst hi (.const c))).port H (h.inputs.scope p)
      (j:=fun y => (i y).2) (Coded.snd hi (.const c)).num

variable [CommRing R] {A : Engine R} {J : X → Job A}

theorem Parameters.selected (h : Parameters Γ J) (hs : ∀ x, Complete (J x) (Γ.mem x))
    (s : R ≃ Fin b) :
    Indexed Γ s (fun x => cubeCode (J x).k) (fun x => cubeCode (J x).k)
      (fun x => A.selected (J x).j (J x).k) := by
  have hn := h.scale.num
  have hx := (h.shear hs).scalarExpand (s:=s) A.scalar
  have hp : Wire Γ (fun x => prodCode (cubeCode (J x).k) (Equiv.refl (Fin A.rank)))
      (fun x => cubeCode (J x).k) (fun _ => Prod.fst) :=
    fun _ _ _ _ _ hi => Coded.fst hi (.const _)
  have ho : Wire Γ (fun x => cubeCode (J x).k)
      (fun x => prodCode (cubeCode (J x).k) (Equiv.refl (Fin A.rank)))
      (fun _ i => (i,⟨0,A.positive⟩)) :=
    fun _ _ _ _ _ hi => Coded.pair hi (Quick.const 0) (.const _)
  exact (hx.input hn hp).post hn ho

end BSV2.Appendix.Gen.Emit
