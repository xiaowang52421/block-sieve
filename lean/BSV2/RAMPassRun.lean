import BSV2.RAMPassMove

/-! Complete scale execution from the bare address tables. Pay for construction, transfer, fast coding, all scans, and recovery. -/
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

theorem pass_run (F : Provider (p^(d+1))) (adj : Bool)
    (h : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (E : Express Γ q) (ha : Frozen Γ loc) (hl : Frozen Γ l) (hs : Frozen Γ s)
    (bs : ∀ y, s y≤H (u y).val.n)
    (room : ∀ y, FitsPass c (u y) (q y) (s y) (loc y))
    (prior : ∀ y, Prior (u y) (Γ.mem y))
    (hc : ∀ y, Capacity F c h (u y))
    (hx : Frozen Γ src) (hd : Frozen Γ dst)
    (hi : ∀ y, src y + cells (u y) (q y) (blockCount (u y) (q y) (s y)) ≤ loc y)
    (ho : ∀ y, dst y + cells (u y) (q y) (blockCount (u y) (q y) (s y)) ≤ loc y)
    (input : ∀ y, Tray (u y) (q y) (src y) (D y) (Γ.mem y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Commit (loc y) (dst y) (cells (u y) (q y) (blockCount (u y) (q y) (s y))) (Γ.mem y) w ∧
      Tray (u y) (q y) (dst y) ((e y).routed adj (D y)) w) := by
  refine use_within (A:=3) (with_pass (e:=e) (R:=fun y => passFee F h (u y) (q y))
    h t E ha hl hs bs room prior ?_) ?_
  · intro Y Δ f r K H
    refine (K.external (D:=fun y => D (f y)) F h adj (fun _ => hc _)
      (hx.scope r) (hd.scope r) (fun _ => hi _) (fun _ => ho _)
      (fun y => (input _).protect (H y) (hi _))).post ?_
    intro y w hw
    obtain ⟨⟨m,h₀,h₁⟩,h₂⟩ := hw
    exact ⟨⟨m,(H y).trans h₀,h₁⟩,h₂⟩
  intro y
  have hn := (SparseCount.need_pos ..).trans_le (e y).count
  have hh : (u y).val.cold h ≤ passFee F h (u y) (q y) :=
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hn)).trans (Nat.le_add_right ..)
  omega

end WideJob
end

end BSV2.RAM.Main.Job
