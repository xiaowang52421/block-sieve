import BSV2.RAMMainMultiply

/-! The panel has one reusable slot. Temporary kernel writes start at
the current output group, never inside the completed prefix. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}


noncomputable section

def workspace (x : Job p d b) := block x.n 15+x.kernelWords

structure Done (x : Job p d b) (A B : x.Band) (m : Mem) (i : ℕ) (w : Mem) : Prop where
  keeps : Keeps (block x.n 13) x.workspace m w
  earlier : ∀ s : x.Index, s.val < i → x.answer A B s w

variable {x : Job p d b} {A B : x.Band} {m u w : Mem} {i : ℕ}

theorem Done.init (x : Job p d b) (A B : x.Band) (m : Mem) : x.Done A B m 0 m :=
  ⟨Keeps.refl _ _ _,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Done.fill (h : x.Done A B m i u) (hk : Keeps (block x.n 13) x.panelSize u w) :
    x.Done A B m i w := by
  have he : block x.n 14 ≤ block x.n 13+x.workspace :=
    (Recovery.block_mono _ (by decide : 14≤15)).trans
      ((Nat.le_add_right ..).trans (Nat.le_add_left ..))
  refine ⟨h.keeps.trans (hk.subset le_rfl (x.panel_room.trans he)),fun s hs => ?_⟩
  exact Freq.Sheet.transfer (h.earlier s hs) hk (Or.inr (x.panel_room.trans (x.offset_start 14 s)))

theorem Done.next (r : x.Index) (h : x.Done A B m r.val u)
    (hk : Keeps (x.offset 14 r) x.kernelWords u w) (ha : x.answer A B r w) :
    x.Done A B m (r.val+1) w := by
  have he : x.offset 14 r ≤ block x.n 15 :=
    (Nat.le_add_right ..).trans ((x.offset_end 14 r).trans (x.packed_room (by decide)))
  have hl := (Recovery.block_mono x.n (by decide : 13≤14)).trans (x.offset_start 14 r)
  refine ⟨h.keeps.trans (hk.subset hl ((Nat.add_le_add_right he _).trans
    (Nat.le_add_left ..))),fun s hs => ?_⟩
  by_cases e : s.val = r.val
  · rwa [Fin.ext e]
  have ht : s.val<r.val := by omega
  exact Freq.Sheet.transfer (h.earlier s ht) hk (Or.inl (x.offset_next 14 ht))

theorem Done.out (h : x.Done A B m x.packet w) :
    Switch.Striped (n:=x.n) (P:=x.P) w (block x.n 14) (x.product A B) :=
  (x.striped ..).mpr fun r => h.earlier r r.isLt

end

end BSV2.RAM.Main.Job
