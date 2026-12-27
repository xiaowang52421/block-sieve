import BSV2.LunaMovesGridEncode

/-! Read the transpose of the geometric bank into packed rows. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open Gen.Curve (rootAt)
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {q : X → Request} {s l loc src dst : X → ℕ}
variable {e : ∀ y, AtScale (u y) (q y) (s y) (l y)}

theorem pullCode_run (t : Live (frame p d b) Γ (fun y => (u y).val))
    (E : Express Γ q) (S : Sizes Γ u q s) (ha : Frozen Γ loc)
    (tab : ∀ y, preparedAt (u y) (q y) (loc y) (Γ.mem y))
    (hg : ∀ y, 0 < (q y).groups)
    (hz : Frozen Γ src) (hd : Frozen Γ dst)
    (hl : ∀ y, endBank (u y) (q y) (loc y) ≤ dst y)
    (hi : ∀ y, src y + columns (u y) (q y)*volume (u y) (q y) ≤ (q y).origin)
    (ho : ∀ y, dst y + blockCount (u y) (q y) (s y)*volume (u y) (q y) ≤ (q y).origin)
    {D : ∀ y, Expanded (u y) (q y)}
    (hD : ∀ y, Stack (u y) ((q y).expand (aux (u y) (q y))) (src y) (D y) (Γ.mem y)) :
    Work Γ (fun y => (e y).fromBands.fee (volume (u y) (q y))) (fun y w =>
      Above (dst y) (Γ.mem y) w ∧
      Tray (u y) (q y) (dst y) (pullCode (s y) (D y)) w) := by
  let : Fact (1 < p^(d+1)) := ⟨lt_of_lt_of_le (by decide : 1<2) (two p d)⟩
  have h : Hankel.Ready Γ (fun y => (e y).fromBands) dst :=
    Hankel.prepare_backward (B:=fun y => Curve.basis p d (samples (u y) (q y)))
      (t:=fun y => rootAt p d _) (fun y => (e y).count) S.rows S.slots S.rank ha hl tab
  have end' y := (Nat.le_add_right ..).trans (ho y)
  have pos y := Curve.rank_pos p d (samples (u y) (q y))
  refine (Hankel.run (D:=fun y => vectors (ravel (D y))) (radix_choice p)
    (radix_unit d (Fact.out : p.Prime)) h E.origin (volume_fast t E) ((width b).scope t)
    (t.wide (bitSpace b _)) end' (fun y => Boundary.lanes_pos ..)
    (fun y => Nat.mul_pos (hg y) (Nat.mul_pos (u y).positive (u y).val.rank_pos))
    (fun y => Nat.mul_pos (pos y) (Nat.mul_pos (pos y) (pos y)))
    (fun y => (SparseCount.need_pos ..).trans_le (e y).count)
    hz (fun y => (vector_memory _).mp ((stack_flat _).mp (hD y))) hi hd
    (fun _ => le_rfl) ho).post ?_
  intro y w hw
  obtain ⟨⟨v,hv,hk⟩,hh⟩ := hw
  refine ⟨(Above.of_keeps hv (end' y)).trans ⟨_,hk⟩,(vector_memory _).mpr ?_⟩
  exact (congrArg (Appendix.Product.Machine.Vectors w (dst y)) ((e y).fast_pull (D y))).mp hh

end
end BSV2.RAM.GridRun.Job.WideJob
