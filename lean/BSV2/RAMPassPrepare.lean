import BSV2.RAMPassChain

/-! Generate both tables from the request. Keep the three dimensions live for every continuation after preprocessing. -/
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

theorem with_pass {R : X → ℕ} {P : X → Mem → Prop}
    (h : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (E : Express Γ q) (ha : Frozen Γ loc) (hl : Frozen Γ l) (hs : Frozen Γ s)
    (bs : ∀ y, s y≤H (u y).val.n)
    (room : ∀ y, FitsPass c (u y) (q y) (s y) (loc y))
    (prior : ∀ y, Prior (u y) (Γ.mem y))
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄,
      Live Γ Δ f → Pass Δ (fun y => u (f y)) (fun y => q (f y)) (fun y => s (f y))
        (fun y => l (f y)) (fun y => loc (f y)) (fun y => e (f y)) c →
      (∀ y, Above (loc (f y)) (Γ.mem (f y)) (Δ.mem y)) →
      Work Δ (fun y => R (f y)) (fun y => P (f y))) :
    Work Γ (fun y => (u y).val.cold h + ((u y).val.cold h + R y)) P := by
  have ht y := (room y).tick
  refine (compile_title h t E ha.num hl hs bs ht e).seq
    (S:=fun y => (u y).val.cold h + R y) ?_
  intro Y Δ f v H
  refine use_title (u:=fun y => u (f y)) (t.trans v) (ha v)
    (fun y => e (f y)) (fun y => (H y).2) ?_
  intro Z Θ g w S
  have r := v.trans w.live
  have hb : Frozen Θ (fun z => bankAt (loc (f (g z)))) :=
    (((ha.scope r).add (.const 1)).add (.const 1)).add (.const 1)
  refine (compile_sheet h (t.trans r) (E.scope r) (S.fast_end hb).num (hl.scope r)
    (hs.scope r) (fun _ => bs _) (fun _ => ht _) (fun z => e (f (g z)))).seq
    (S:=fun z => R (f (g z))) ?_
  intro W Ψ k i V
  have stable y : Above (loc (f (g (k y)))) (Γ.mem (f (g (k y)))) (Ψ.mem y) := by
    refine Above.trans (H (g (k y))).1 ?_
    rw [← w.memory]
    exact (V y).1.lower (sheet_after ..)
  refine next (r.trans i) ⟨t.trans (r.trans i),E.scope (r.trans i),S.scope i,
    ha.scope (r.trans i),fun _ => room _,?_⟩ stable
  intro y
  refine ⟨(prior _).advance (stable y) (room _).start,?_,(V y).2⟩
  refine prep_retain ?_ (V y).1 le_rfl
  rw [w.memory]
  exact (H _).2.2.2.2

end WideJob
end

end BSV2.RAM.Main.Job
