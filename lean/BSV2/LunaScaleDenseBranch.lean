import BSV2.RAMEmitLayer
import BSV2.RAMWarmDense
import BSV2.RAMLongMasked

/-! Select the sparse or dense implementation of an actual stored layer. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Recovery (block)
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]
  {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {F : Provider (p^(d+1))} {j R : X → ℕ} {i c : ℕ} {rev : Bool}
  {A : ∀ y, (u y).val.StripeRow}
  {m v w : Mem} {j₀ : ℕ}

theorem base_region (z : WideJob p d b) (h : Above (baseAt z) m v) :
    Region z.val.n 13 m v := by
  obtain ⟨_,hk⟩ := h
  have hb : block z.val.n 13 ≤ baseAt z :=
    (show block z.val.n 13 ≤ tableAt z from Nat.le_add_right ..).trans
      ((above z).trans (Nat.le_succ _))
  exact Region.of_keeps hk hb

theorem base_mask (z : WideJob p d b) (h : Above (baseAt z) m v)
    (hm : z.val.Mask rev i (block z.val.n 13) m) :
    z.val.Mask rev i (block z.val.n 13) v := by
  obtain ⟨_,hk⟩ := h
  apply hm.left hk
  unfold baseAt countAt tableAt
  omega

theorem base_commit (z : WideJob p d b) (hi : i < 13) (h : Above (baseAt z) m v)
    (g : z.val.Changed i j₀ v w) : z.val.Changed i j₀ m w := by
  have q := base_region z h
  exact ⟨(q.lower hi.le).trans g.region,(Touch.scratch q).trans g.touch⟩

theorem choose_dense (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hi : i < 13) (hj : Frozen Γ j) (he : ∀ y, j y < H (u y).val.n+3)
    (hq : ∀ y, Capacity F c 4 (u y))
    (hm : ∀ y, (u y).val.Mask rev (j y) (block (u y).val.n 13) (Γ.mem y))
    (hd : ∀ y, (u y).val.LayerStored (Γ.mem y) i (j y) (A y))
    (hα : ∀ y, F.alpha (u y).val.n ≤ 1)
    (cost : ∀ y, ¬ sparseJ (u y) (j y) → fullCost F 4 (u y) ≤ R y)
    (sparse : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      SparseLayer Δ (fun y => u (f y)) F (fun y => j (f y)) →
      (∀ y, (u (f y)).val.Mask rev (j (f y)) (block (u (f y)).val.n 13) (Δ.mem y)) →
      (∀ y, (u (f y)).val.LayerStored (Δ.mem y) i (j (f y)) (A (f y))) →
      Work Δ (fun y => R (f y)) (fun y w =>
        (u (f y)).val.Changed i (j (f y)) (Δ.mem y) w ∧
        (u (f y)).val.LayerStored w i (j (f y)) ((u (f y)).val.applyRow rev (j (f y)) (A (f y))))) :
    Work Γ (fun y => (u y).val.cold 4 + R y) (fun y w =>
      (u y).val.Changed i (j y) (Γ.mem y) w ∧
      (u y).val.LayerStored w i (j y) ((u y).val.applyRow rev (j y) (A y))) := by
  let : Fact (1 < p^(d+1)) := ⟨(by decide : 1 < 2).trans_le (Job.two p d)⟩
  refine choose_layers (loc:=fun y => baseAt (u y)) 4 t hj he
    (origin.scope t) ?_ ?_
  · intro Y Δ f v hab hs hb hc
    have region y := base_region (u (f y)) (hab y)
    have q := sparse v ⟨t.trans v,fun y => hα (f y),hs,hb,hc⟩
      (fun y => base_mask (u (f y)) (hab y) (hm (f y)))
      (fun y => (hd (f y)).scratch hi (he (f y)) (region y))
    exact q.post fun y _ h => ⟨base_commit (u (f y)) hi (hab y) h.1,h.2⟩
  · intro Y Δ f v hab hs
    have region y := base_region (u (f y)) (hab y)
    have q := dense (F:=F) (c:=c) (h:=4) (rev:=rev) (A:=fun y => A (f y))
      (t.trans v) hi (hj.scope v) (fun y => he (f y)) (fun y => hq (f y))
      (fun y => base_mask (u (f y)) (hab y) (hm (f y)))
      (fun y => (hd (f y)).scratch hi (he (f y)) (region y))
    exact (q.mono fun y => cost (f y) (hs y)).post fun y _ h =>
      ⟨base_commit (u (f y)) hi (hab y) h.1,h.2⟩

end
end BSV2.RAM.Main.Job.WideJob
