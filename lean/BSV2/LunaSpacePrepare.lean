import BSV2.LunaSpaceStart

/-! Fill the physical flags by reading the inverse chart and source mask. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Recovery (block gap)
open BSV2.RAM
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset
noncomputable section
variable {p d b : ℕ} [hp : Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b} {dst j : X → ℕ}

private theorem table_end (z : WideJob p d b) :
    tableAt z + z.val.P.N + points z ≤ baseAt z := by
  rw [number]
  unfold baseAt countAt
  omega

private theorem mask_end (z : WideJob p d b) :
    block z.val.n 13 + z.val.P.N ≤ baseAt z := by
  unfold baseAt countAt tableAt
  omega

set_option maxHeartbeats 600000 in
theorem prepare_flags (rev : Bool) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hd : Frozen Γ dst)
    (ht : ∀ y, Directions (Γ.mem y) (tableAt (u y)) (chart (u y)))
    (hm : ∀ y, (u y).val.Mask rev (j y) (block (u y).val.n 13) (Γ.mem y))
    (hh : ∀ y, baseAt (u y) ≤ dst y) :
    Work Γ (fun y => points (u y)) (fun y w =>
      Keeps (dst y) (points (u y)) (Γ.mem y) w ∧
      Flags w (dst y) ((startSet (u y) rev (j y)).map (code (u y)).toEmbedding)) := by
  classical
  refine Work.fill (F:=fun y i v =>
    v = if i ∈ (startSet (u y) rev (j y)).map (code (u y)).toEmbedding then 1 else 0)
    hd (point_count (u:=u) t).num ?_
  intro Y Δ f s i hi hl hk
  let k : ∀ y, Fin (points (u (f y))) := fun y => ⟨i y,hl y⟩
  have htab : ∀ y, AddrTable (Δ.mem y)
      (tableAt (u (f y))+(u (f y)).val.P.N) (chart (u (f y))).symm := fun y =>
    (ht (f y)).2.retain (hk y) (.inl ((table_end (u (f y))).trans (hh (f y))))
  have hidx : Quick Δ (fun y => ((chart (u (f y))).symm (k y)).val) :=
    AddrTable.read (e:=fun y => (chart (u (f y))).symm) (i:=k)
      ((tables.add shape.cols) (t.trans s)) (shape.cols (t.trans s)).wide hi.num htab
  have hval : ∀ y, Δ.mem y
      (block (u (f y)).val.n 13 + ((chart (u (f y))).symm (k y)).val) =
      if k y ∈ (startSet (u (f y)) rev (j (f y))).map (code (u (f y))).toEmbedding
        then 1 else 0 := by
    intro y
    have he : Δ.mem y
        (block (u (f y)).val.n 13 + ((chart (u (f y))).symm (k y)).val) =
        Γ.mem (f y) (block (u (f y)).val.n 13 + ((chart (u (f y))).symm (k y)).val) :=
      hk y _ (.inl ((Nat.add_lt_add_left ((chart (u (f y))).symm (k y)).isLt _).trans_le
        ((mask_end (u (f y))).trans (hh (f y)))))
    have he' : Δ.mem y
        (block (u (f y)).val.n 13 + ((startChart (u (f y))).symm (k y)).val) =
        if (startChart (u (f y))).symm (k y) ∈ (u (f y)).val.support rev (j (f y))
          then 1 else 0 :=
      he.trans (hm (f y) ((startChart (u (f y))).symm (k y)))
    by_cases h : k y ∈ (startSet (u (f y)) rev (j (f y))).map (code (u (f y))).toEmbedding
    · rw [ite_eq_left h]
      exact he'.trans (ite_eq_left ((startSet_iff (u (f y)) rev (j (f y)) (k y)).mp h))
    · rw [ite_eq_right h]
      exact he'.trans (ite_eq_right (fun h' => h
        ((startSet_iff (u (f y)) rev (j (f y)) (k y)).mpr h')))
  have hb : Wide Δ (fun y =>
      if k y ∈ (startSet (u (f y)) rev (j (f y))).map (code (u (f y))).toEmbedding
        then 1 else 0) :=
    (Bound.const 1).mono (fun _ => by split <;> decide)
  exact ⟨_, ((((gapAt 13) (t.trans s)).add hidx).read hval hb), fun _ => rfl⟩

end
end BSV2.RAM.Main.Job.WideJob

