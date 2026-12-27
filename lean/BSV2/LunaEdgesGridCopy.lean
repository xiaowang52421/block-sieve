import BSV2.GridRunPassState
import BSV2.LunaEdgesGridSheetSource
import BSV2.LunaSectionGridSheetBudget

/-! Copy the packed scan tray to the output area without changing lower memory. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {q : X → Request} {s l src dst : X → ℕ}
variable {e : ∀ y, AtScale (u y) (q y) (s y) (l y)}
variable {D : ∀ y, BundleInput (u y) (q y) (s y)}
variable {z : WideJob p d b} {v : Request} {J a j : ℕ} {m w : Mem}

omit [Fact p.Prime] in
 theorem Tray.protect {D : Blocks z v J} (H : Tray z v a D m) (hg : Above j m w)
    (hr : a + cells z v J ≤ j) : Tray z v a D w := by
  obtain ⟨_,hk⟩ := hg
  rw [tray_rows] at H ⊢
  exact H.retain (Separate.keep (.inl hr) hk)

theorem stage_copy (F : Kernel (p^(d+1))) (h : ℕ)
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
  have hs := t.wide (bitSpace (b:=b) (p^(d+1)))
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

end
end BSV2.RAM.GridRun.Job.WideJob

