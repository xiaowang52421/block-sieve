import BSV2.RAMBatchCopy
import BSV2.RAMDotRun

/-! Pad only the missing rows, without ever reading beyond the original physical batch. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes RowMem
open Appendix.Product.Machine.Scale (Groups)
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a z k N M U : X → ℕ}

variable {K : X → ℕ} {A B : ∀ x, Rows b (L x) (k x) (N x) (U x)}

def padded {L k N U : ℕ} (K : ℕ) (A : Rows b L k N U) : Rows b L K N U :=
  fun i => if h : i.val < k then A ⟨_,h⟩ else 0

theorem Work.pad_rows (ha : Frozen Γ a) (hz : Frozen Γ z) (hk : Frozen Γ k) (hK : Quick Γ K)
    (hn : Frozen Γ N) (hu : Frozen Γ U) (hl : Frozen Γ L)
    (hs : Wide Γ (fun x => 2^(b*L x)))
    (hd : ∀ x, PackedRows (Γ.mem x) (a x) (A x))
    (sd : ∀ x, a x+k x*(N x*U x) ≤ z x) :
    Work Γ (fun x => K x*(N x*U x)) (fun x w =>
      Keeps (z x) (K x*(N x*U x)) (Γ.mem x) w ∧
      PackedRows w (z x) (padded (K x) (A x))) := by
  refine Work.rows hz hK hn hu ?_
  intro Y Δ f t i j r ci cj cr H
  refine PackedQuery.casesOn (ci.less (hk t)) ?_ ?_
  · intro Z Θ g v hi
    refine (PackedRows.read (D:=fun y => A (f (g y)))
      (i:=fun y => ⟨_,hi y⟩) (j:=fun y => j (g y)) (l:=fun y => r (g y))
      (ha (t.trans v.live)) (hn (t.trans v.live)) (hu (t.trans v.live))
      ((t.trans v.live).wide hs) (ci.scope v) (cj.scope v) (cr.scope v) ?_).congr ?_
    · intro y
      rw [v.memory]
      exact (hd _).retain (Separate.keep (.inl (sd _)) (H (g y)))
    intro y
    simp only [padded,hi y,↓reduceDIte]
  intro Z Θ g v hi
  exact (PackedQuery.blank (hl (t.trans v.live)) ((t.trans v.live).wide hs)).congr
    fun y => by simp only [padded,hi y,↓reduceDIte]; rfl

end BSV2.RAM
