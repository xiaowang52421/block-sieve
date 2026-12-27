import BSV2.RAMEdgeGenerate

/-! An emitted scalar is read once and kept in a register. The accumulator survives the temporary writes above the workspace boundary. -/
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
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}
variable {D A₀ B : ∀ y, Plate (u y)} {R S len : X → ℕ}

variable {a : X → ℕ}

theorem Commit.of_above {r t l : ℕ} (h : Above r m w) : Commit r t l m w :=
  ⟨_,h,Keeps.refl _ _ _⟩

theorem Generated.bind {P : X → Mem → Prop} (gen : Generated Γ u a)
    (hl : Frozen Γ loc) (ha : Wide Γ a)
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Above (loc (f y)) (Γ.mem (f y)) (Δ.mem y)) →
      Frozen Δ (fun y => a (f y)) →
      Scaled Δ (fun y => limit (u (f y)).val.n) (fun y => R (f y)) (fun y => P (f y))) :
    Scaled Γ (fun y => limit (u y).val.n) R P := by
  refine (gen.run (hl (.refl _)) R).chain (fun _ => Nat.pow_pos (by decide)) ?_
  intro Y Δ f t G
  have read := (hl t).read (fun y => (G y).2) (t.wide ha)
  obtain ⟨k,h⟩ := next (t.trans (Δ.extend (fun y => a (f y))).live) (fun y => (G y).1)
    (Frozen.reg 0 read.wide fun _ => rfl)
  exact ⟨k,Work.save read h⟩

theorem Accrues.bind (gen : Generated Γ u a)
    (hl : Frozen Γ loc) (hd : ∀ y, dst y + extent (u y) ≤ loc y) (ha : Wide Γ a)
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Commit (loc (f y)) (dst (f y)) (extent (u (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      Frozen Δ (fun y => a (f y)) →
      Accrues Δ (fun y => u (f y)) (fun y => dst (f y)) (fun y => loc (f y))
        (fun y => R (f y)) (fun y => B (f y))) :
    Accrues Γ u dst loc R B := by
  intro Y Δ f t A H
  refine (gen.scope t).bind (hl.scope t) (t.wide ha) ?_
  intro Z Θ g r G read
  have K := next (t.trans r) (fun y => (H (g y)).1.trans (.of_above (G y))) read
  have s := K (.refl _) (fun y => A (g y))
    (fun y => ⟨Commit.refl _ _ _ _,hold (H (g y)).2 (G y) (hd _)⟩)
  exact s.post fun y _ hw => ⟨(Commit.of_above (G y)).trans hw.1,hw.2⟩

theorem Accrues.cost (k c : ℕ) (h : Accrues Γ u dst loc R B)
    (he : ∀ y, R y+1 ≤ c*((S y+1)*limit (u y).val.n^k)) : Accrues Γ u dst loc S B :=
  fun _ _ _ t A H => (h t A H).cost (c:=c) (k:=k) (fun _ => he _)

end WideJob
end

end BSV2.RAM.Main.Job
