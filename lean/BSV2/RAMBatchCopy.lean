import BSV2.RAMBatchAccess

/-! Copy a full tensor batch without computing a single mathematical site
label. Only the physical row number is used by the RAM. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes RowMem
open Appendix.Product.Machine.Scale (Groups)
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a z k N M U : X → ℕ}

open Appendix.Product.Machine.Scale (Data)
variable {I : X → Type} {C : ∀ x, I x ≃ Fin (N x)}
  {D : ∀ x, Fin (k x) → I x × Fin (U x) → V b (L x)}

def flattenRows {J : Type} {N L k U : ℕ} (C : J ≃ Fin N)
    (D : Fin k → J × Fin U → V b L) : Rows b L k N U :=
  fun i j => D i (C.symm j.1,j.2)

omit [NeZero b] in
theorem flatten_iff {J : Type} {N L k U a : ℕ} {m : Mem} {C : J ≃ Fin N}
    {D : Fin k → J × Fin U → V b L} :
    PackedRows m a (flattenRows C D) ↔ Groups C m a D := by
  rw [PackedRows.groups C]
  have e : PackedRows.labeled C (flattenRows C D)=D := by
    funext i j
    simp [PackedRows.labeled,flattenRows]
  rw [e]

theorem Work.copy_groups (ha : Frozen Γ a) (hz : Frozen Γ z)
    (hk : Quick Γ k) (hn : Frozen Γ N) (hu : Frozen Γ U)
    (hs : Wide Γ (fun x => 2^(b*L x)))
    (hd : ∀ x, Groups (C x) (Γ.mem x) (a x) (D x))
    (sd : ∀ x, Separate (a x) (k x*(N x*U x)) (z x) (k x*(N x*U x))) :
    Work Γ (fun x => k x*(N x*U x)) (fun x w =>
      Keeps (z x) (k x*(N x*U x)) (Γ.mem x) w ∧ Groups (C x) w (z x) (D x)) := by
  refine (Work.rows (D:=fun x => flattenRows (C x) (D x)) hz hk hn hu ?_).post
    fun _ _ h => ⟨h.1,flatten_iff.mp h.2⟩
  intro Y Δ f t i j l ci cj cl H
  exact PackedRows.read (D:=fun y => flattenRows (C (f y)) (D (f y))) (i:=i) (j:=j) (l:=l)
    (ha t) (hn t) (hu t) (t.wide hs) ci cj cl
    fun y => (flatten_iff.mpr (hd _)).retain ((sd _).keep (H y))

end BSV2.RAM
