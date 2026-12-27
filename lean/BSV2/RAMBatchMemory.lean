import BSV2.RAMBatchWrite
import BSV2.RAMWorkDirections

/-! Expose the same physical batch under an arbitrary site labeling. Reads use
one computed address per packed word, including for dependent array lengths. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes RowMem
open Appendix.Product.Machine.Scale (Groups)
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a z k N M U : X → ℕ}

namespace PackedRows
section
variable {I : Type} {K M N U L a z : ℕ} {m w : Mem}
  {D : Rows b L K N U}

def labeled (C : I ≃ Fin N) (D : Rows b L K N U) (i : Fin K) (j : I × Fin U) :=
  D i (C j.1,j.2)

omit [NeZero b] in
theorem groups (C : I ≃ Fin N) :
    PackedRows m a D ↔ Groups C m a (labeled C D) := by
  refine ⟨fun h i j l => h i (C j) l,fun h i j l => ?_⟩
  obtain ⟨j,rfl⟩ := C.surjective j
  exact h i j l

omit [NeZero b] in
theorem retain (h : PackedRows m a D)
    (he : ∀ r, a ≤ r → r < a+K*(N*U) → w r=m r) : PackedRows w a D :=
  (groups (Equiv.refl _)).mpr (((groups (Equiv.refl _)).mp h).retain he)

omit [NeZero b] in
theorem rank {T : ℕ} (h : PackedRows m a D) (e : T=U) :
    PackedRows m a (U:=T) (fun i j => D i (j.1,Fin.cast e j.2)) := by
  subst T
  exact h
end

variable {D : ∀ x, Rows b (L x) (k x) (N x) (U x)}

theorem read {i : ∀ x, Fin (k x)} {j : ∀ x, Fin (N x)} {l : ∀ x, Fin (U x)}
    (ha : Quick Γ a) (hN : Quick Γ N) (hU : Quick Γ U) (hs : Wide Γ (fun x => 2^(b*L x)))
    (hi : Quick Γ (fun x => (i x).val)) (hj : Quick Γ (fun x => (j x).val))
    (hl : Quick Γ (fun x => (l x).val)) (h : ∀ x, PackedRows (Γ.mem x) (a x) (D x)) :
    PackedQuery Γ (fun x => D x (i x) (j x,l x)) :=
  PackedQuery.read (((ha.add (hi.mul (hN.mul hU))).add (hj.mul hU)).add hl)
    hs fun x => h x _ _ _

end PackedRows

theorem AddrTable.read {e : ∀ x, Fin (N x) ≃ Fin (M x)} {i : ∀ x, Fin (N x)}
    (ha : Quick Γ a) (hm : Wide Γ M) (hi : Quick Γ (fun x => (i x).val))
    (h : ∀ x, AddrTable (Γ.mem x) (a x) (e x)) :
    Quick Γ (fun x => (e x (i x)).val) :=
  (ha.add hi).read (fun x => h x (i x)) (hm.mono fun x => (e x (i x)).isLt.le)

end BSV2.RAM
