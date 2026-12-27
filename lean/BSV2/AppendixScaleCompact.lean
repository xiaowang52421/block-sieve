import BSV2.AppendixScaleAxisCycle

/-! A monomial layer confined to J restricts to every whole J-fiber
selection. The compact addresses use the same ranks as paired layers. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
variable {b B L U G a h : ℕ} {m : Mem}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {I : Fin G → Type} [∀ i, Fintype (I i)]
variable {J : Finset (Fin G)}

noncomputable def encoding (D : Grid.Layout I) : D.Site ≃ Fin D.V :=
  Equiv.ofBijective D.index D.index_bijective

theorem encoding_apply (D : Grid.Layout I) (x : D.Site) : encoding D x = D.index x := rfl

theorem axis_closed (D : Grid.Layout I) (M : ∀ i, Mono (I i) E) (hw : Whole J D.selected) :
    ∀ x, x∈D.selected ↔ (Mono.parallel (Mono.mask M J)).perm x∈D.selected := by
  intro x
  apply hw
  intro i hi
  change x i=(Mono.mask M J i).perm (x i)
  rw [Mono.mask,ite_eq_right hi]
  rfl

def narrow (D : Grid.Layout I) (T : Mono (Address I) E)
    (cl : ∀ x, x∈D.selected ↔ T.perm x∈D.selected) : Mono D.Site E :=
  ⟨T.perm.subtypeEquiv cl,fun x => T.scale x.val⟩

omit [CommRing E] in
theorem narrow_source (D : Grid.Layout I) (T : Mono (Address I) E)
    (cl : ∀ x, x∈D.selected ↔ T.perm x∈D.selected) (x : D.Site) :
    ((narrow D T cl).perm.symm x).val=T.perm.symm x.val := rfl

def gather (D : Grid.Layout I) (X : Address I × Fin U → V b L) (x : D.Site × Fin U) :=
  X (x.1.val,x.2)

def inflate [∀ i, DecidableEq (I i)] (D : Grid.Layout I) (X : D.Site × Fin U → V b L) (x : Address I × Fin U) :=
  if hx : x.1∈D.selected then X (⟨x.1,hx⟩,x.2) else 0

theorem action_gather (D : Grid.Layout I) (T : Mono (Address I) E)
    (cl : ∀ x, x∈D.selected ↔ T.perm x∈D.selected) (W : PowerVec (ZMod b) E U)
    (rev : Bool) (X : Address I × Fin U → V b L) :
    action W (narrow D T cl) rev (gather D X)=gather D (action W T rev X) := by
  cases rev <;> rfl

theorem selected_eq [∀ i, DecidableEq (I i)] (D : Grid.Layout I) (M : ∀ i, Mono (I i) E)
    (hw : Whole J D.selected) (W : PowerVec (ZMod b) E U)
    (rev : Bool) (X : Address I × Fin U → V b L) (x : Address I × Fin U) (j : Fin L) :
    inflate D (action W (narrow D (Mono.parallel (Mono.mask M J)) (axis_closed D M hw))
      rev (gather D X)) x j =
    let A := W.expandMatrix (partialOp (Mono.axes M) J)
    Coding.selected (if rev then A.transpose else A) (Coding.strip U D.selected)
      (fun y => X y j) x := by
  rw [action_gather]
  dsimp only
  rw [Mono.partial_eq]
  by_cases hx : x.1∈D.selected
  · simp only [inflate,Coding.selected,Coding.strip_mem,hx,dite_true,ite_true,gather]
    exact action_eq W _ rev X j x
  · simp only [inflate,Coding.selected,Coding.strip_mem,hx,dite_false,ite_false,Pi.zero_apply]

theorem raw_copy_ok [NeZero b] (s : Mem) {xs : Fin U → ZMod b} (hb : b≤B)
    (hsrc : a+U≤h) (hdst : h+U≤B) (hx : Raw m a xs) :
    ∃ v, Cmd.Runs m (frame s [U,a,h]) B (3+U*11) v copyCode ∧
      Keeps h U m v ∧ Raw v h xs := by
  let z := frame s [U,a,h]
  let P := fun i x => ∀ hi : i<U, x=(xs ⟨i,hi⟩).val
  have step (i : ℕ) (hi : i<U) (v : Mem) (hv : Keeps h i m v) (_ : Filled h i P v) :
      ∃ x, Runs v (push z i) B 4 x (indexE 2 (reg 0)) ∧ P i x := by
    let f := push z i
    have h₀ := slot_ok v 0 (s:=f) (x:=i) rfl (show i≤B by omega)
    have h₂ := slot_ok v 2 (s:=f) (x:=a) rfl (show a≤B by omega)
    have hvx := hx.transfer hv (Or.inl hsrc)
    exact ⟨_,hvx.access hb (hsrc.trans (by omega)) h₂ ⟨i,hi⟩ h₀,fun _ => rfl⟩
  obtain ⟨v,hv,hk,hw⟩ := stream_ok (s:=z) (i:=2) (j:=0) hdst rfl rfl P step
  exact ⟨v,hv,hk,fun i => hw _ i.isLt i.isLt⟩

end BSV2.Appendix.Product.Machine.Scale.Compact
