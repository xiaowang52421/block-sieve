import BSV2.RAMPassSpace

/-! Track the two address directions, physical axis count, coefficient bank and sparse decoding sheet while the tray changes. -/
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

structure Prior (z : WideJob p d b) (m : Mem) : Prop where
  paths : Directions m (tableAt z) (chart z)
  count : m (countAt z)=axes z

omit [Fact (1<p^(d+1))] in
theorem Prior.advance (h : Prior z m) (g : Above a m w) (ha : baseAt z≤a) : Prior z w := by
  obtain ⟨k,hk⟩ := g
  exact ⟨directions_left h.paths hk ((Nat.le_succ _).trans ha),
    (hk _ (.inl ha)).trans h.count⟩

structure InPlace (e : AtScale z v β i) (a : ℕ) (m : Mem) : Prop extends Prior z m where
  bank : preparedAt z v (bankAt a) m
  sheet : e.Stored (sheetAt z v a) m

theorem InPlace.advance {e : AtScale z v β i} (h : InPlace e a m)
    (g : Above (trayAt z v β a) m w) (ha : baseAt z≤a) : InPlace e a w := by
  refine ⟨h.toPrior.advance g (ha.trans (tray_after ..)),prep_retain h.bank g (Nat.le_add_right ..),?_⟩
  obtain ⟨_,hk⟩ := g
  exact h.sheet.retain hk le_rfl

structure Pass (Γ : Frame X) (u : X → WideJob p d b) (q : X → Request)
    (s l loc : X → ℕ) (e : ∀ x, AtScale (u x) (q x) (s x) (l x)) (c : ℕ) where
  live : Live (frame p d b) Γ (fun y => (u y).val)
  req : Express Γ q
  dims : Sizes Γ u q s
  low : Frozen Γ loc
  room : ∀ y, FitsPass c (u y) (q y) (s y) (loc y)
  data : ∀ y, InPlace (e y) (loc y) (Γ.mem y)

def Pass.advance (H : Pass Γ u q s l loc e c) (t : Live Γ Δ g)
    (r : ∀ y, Above (trayAt (u (g y)) (q (g y)) (s (g y)) (loc (g y))) (Γ.mem (g y)) (Δ.mem y)) :
    Pass Δ (fun y => u (g y)) (fun y => q (g y)) (fun y => s (g y))
      (fun y => l (g y)) (fun y => loc (g y)) (fun y => e (g y)) c :=
  ⟨H.live.trans t,H.req.scope t,H.dims.scope t,H.low.scope t,fun _ => H.room _,
    fun y => (H.data _).advance (r y) (H.room _).start⟩

end WideJob
end

end BSV2.RAM.Main.Job
