import BSV2.RAMSheetHeader

/-! The fast program generates the sizes and geometric coefficients before the sparse decoding table. -/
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

variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}

omit [Fact (1<p^(d+1))] in
theorem compile_title (h : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (E : Express Γ q) (ha : Quick Γ loc) (hl : Frozen Γ l) (hs : Frozen Γ s)
    (bs : ∀ y, s y≤H (u y).val.n) (ht : ∀ y, (q y).ref<clockAt (u y))
    (spec : ∀ y, AtScale (u y) (q y) (s y) (l y)) :
    Work Γ (fun y => (u y).val.cold h) (fun y w =>
      Above (loc y) (Γ.mem y) w ∧ title (u y) (q y) (s y) (loc y) w) := by
  let D := surveyOf (u:=u) t E ha hl hs bs ht spec
  have k := Strip.one D.group_size.count
  have r := Strip.one D.bands_count.count
  have b' := Strip.one D.extension.count
  have T := k.append (r.append (b'.append (D.bands_count.bank p d)))
  obtain ⟨m,H⟩ := ((warm p d b).view t).execute ha T.output
  refine charge_setup (f:=fun y => (u y).val) h m
    (H.post fun _ _ h' => ⟨⟨_,h'.1⟩,h'.2⟩) ?_
  intro y
  exact (Nat.le_mul_of_pos_left _ ((Nat.pow_pos (by decide : 0<2)).trans_le (u y).property)).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0<3))

omit [Fact (1<p^(d+1))] in
theorem Sizes.fast_end (h : Sizes Γ u q s) (ha : Frozen Γ loc) :
    Frozen Γ (fun x => endBank (u x) (q x) (loc x)) := by
  have c : Frozen Γ (fun x => 2*samples (u x) (q x)) :=
    fun _ _ _ t => (Quick.const 2).mul (h.slots t)
  have k := (h.rank.mul (h.rank.mul h.rank)).mul c
  exact ((ha.add k).add k).add k

end WideJob
end

end BSV2.RAM.Main.Job
