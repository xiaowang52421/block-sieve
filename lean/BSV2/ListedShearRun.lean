import BSV2.ListedShearDecode
import BSV2.LunaRateVDenseHeaders

/-! The entire shear decoded from the actual pages and ledger agrees with the simultaneous tensor product. No tag or mathematical table is passed to the decoder. -/
namespace BSV2.Appendix.Gen.Emit.Grid.LedgerView
open RAM Tensor SparseCount Bank
variable {b G K v t o k N V : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {D : Layout I} {m : RAM.Mem} {α : ℝ}
noncomputable section

variable [NeZero b] (U : UniformShear b α)

theorem dispatch_eq (h : Ledger D m o) (hp : U.Pages t K m)
    (hw : ∀ j, dim D.pairs (tagAt D j) ≤ K) (x : Fin D.V → ZMod b)
    (y : Address I → ZMod b) (hx : ∀ i, x (D.index i) = y i.val) (a : D.Site) :
    dispatch b U.factor K (total I) m t o x (D.index a) =
      Listed.globalAction D.pairs (tagAt D) y a.val := by
  obtain ⟨p,rfl⟩ := (blockSite_bijective D).2 a
  rw [dispatch_block h,Listed.runPage_onCube U _ _ (hp _ (hw p.1))]
  have ha := Listed.globalAction_dest D.pairs (tagAt D) y p
  rw [blockSite_dest] at ha
  rw [ha]
  have he : (fun i => x (D.index (blockSite D ⟨p.1,i⟩))) ∘ localCode D.pairs (tagAt D p.1) =
      fun u => y (SparseCount.decode D.pairs (tagAt D p.1) u) := by
    funext u
    rw [Function.comp_apply,hx]
    change y (SparseCount.decode D.pairs (tagAt D p.1)
      ((localCode _ _).symm (localCode _ _ u))) = _
    rw [Equiv.symm_apply_apply]
  rw [he]

def applyPage (b v K : ℕ) (C : Radix.Letters I) (m : Mem) (t o : ℕ)
    (x : Address I → ZMod b) (y : Address I) :=
  dispatch b v K (total I) m t o (x ∘ (Radix.code C).symm) (Radix.code C y)

variable {C : Radix.Letters I} {Q : Pairs I}

omit [NeZero b] [∀ i, DecidableEq (I i)] in
theorem full_volume (C : Radix.Letters I) (Q : Pairs I) :
    (Layout.full C Q).V = total I := Finset.card_univ

theorem applyPage_eq (h : Ledger (Layout.full C Q) m o)
    (hp : U.Pages t (denseK G (total I)) m) (x : Address I → ZMod b) (y : Address I) :
    applyPage b U.factor (denseK G (total I)) C m t o x y =
      Listed.globalAction Q (tagAt (Layout.full C Q)) x y := by
  let D := Layout.full C Q
  have he : D.V = total I := full_volume C Q
  have hw (j) : dim D.pairs (tagAt D j) ≤ denseK G (total I) := by
    rw [← he]
    exact layout_width_le D (J:=Finset.univ)
      (fun i hi => (hi (Finset.mem_univ i)).elim)
      (by simp) (nodeAt D j)
  let v := fun i : Fin D.V => x ((Radix.code C).symm (Fin.cast he i))
  have hk (z : D.Site) : Fin.cast he (D.index z) = Radix.code C z.val :=
    Fin.ext (full_index C Q z)
  have hx (z : D.Site) : v (D.index z)=x z.val := by
    simp only [v,hk,Equiv.symm_apply_apply]
  let a : D.Site := ⟨y,Finset.mem_univ y⟩
  have hh := dispatch_eq U h hp hw v x hx a
  have eq (V : ℕ) (e : V=total I) (i : Fin V) :
      dispatch b U.factor (denseK G (total I)) (total I) m t o
        (fun j : Fin V => x ((Radix.code C).symm (Fin.cast e j))) i =
      dispatch b U.factor (denseK G (total I)) (total I) m t o
        (x ∘ (Radix.code C).symm) (Fin.cast e i) := by
    subst V
    rfl
  rw [eq D.V he,hk] at hh
  exact hh

end

end BSV2.Appendix.Gen.Emit.Grid.LedgerView
