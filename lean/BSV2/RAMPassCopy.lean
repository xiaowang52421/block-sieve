import BSV2.RAMPassPrepare

/-! Charge both external transfers of the block tray. An external input can safely share the eventual output address. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable [Fact (1<p^(d+1))]
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}

variable {src : X → ℕ} {D : ∀ y, BundleInput (u y) (q y) (s y)}

omit [Fact (1<p^(d+1))] in
theorem Tray.protect {J : ℕ} {D : Blocks z v J} (H : Tray z v a D m) (hg : Above j m w)
    (hr : a + cells z v J ≤ j) : Tray z v a D w := by
  obtain ⟨_,hk⟩ := hg
  rw [tray_rows] at H ⊢
  exact H.retain (Separate.keep (.inl hr) hk)

theorem stage_copy (F : Provider (p^(d+1))) (h : ℕ)
    (t : Live (frame p d b) Γ (fun y => (u y).val))
    (E : Express Γ q) (S : Sizes Γ u q s) (e : ∀ y, AtScale (u y) (q y) (s y) (l y))
    (ha : Frozen Γ src) (hd : Frozen Γ dst)
    (H : ∀ y, Tray (u y) (q y) (src y) (D y) (Γ.mem y))
    (hsep : ∀ y, let L := cells (u y) (q y) (blockCount (u y) (q y) (s y))
                 Separate (src y) L (dst y) L) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Keeps (dst y) (cells (u y) (q y) (blockCount (u y) (q y) (s y))) (Γ.mem y) w ∧
      Tray (u y) (q y) (dst y) (D y) w) := by
  have hn := point_count (u:=u) t
  have hu := order_fast (u:=u) t
  have hs := t.wide (bitSpace (p^(d+1)))
  refine within_pass (A:=2) ((Work.rows (D:=fun y => asRows (D y))
    hd (S.rows.mul E.groups).num hn hu ?_).post ?_) ?_
  · intro Y Δ f v i j k ci cj ck r
    exact PackedRows.read (D:=fun y => asRows (D (f y))) (i:=i) (j:=j) (l:=k)
      (ha v) (hn v) (hu v) (v.wide hs) ci cj ck
      fun y => ((tray_rows _).mp (H _)).retain ((hsep _).keep (r y))
  · exact fun _ _ hh => ⟨hh.1,(tray_rows _).mpr hh.2⟩
  intro y
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (e y).columns_le)).trans
    (column_bill F (u y) (q y))

end WideJob
end

end BSV2.RAM.Main.Job
