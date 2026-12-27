import BSV2.RAMWarmCount

/-! Memory invariants that persist through preparation and through every
application of the appendix operator on the same layer. -/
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

structure Installed (z : WideJob p d b) (rev : Bool) (j : ℕ) (m w : Mem) : Prop where
  work : Region z.val.n 13 m w
  flags : z.val.Mask rev j (block z.val.n 13) w
  paths : Directions w (tableAt z) (chart z)
  count : w (countAt z) = axes z

variable {z : WideJob p d b} {m w v : Mem} {i t l s : ℕ} {rev : Bool}

theorem directions_left (q : Directions m (tableAt z) (chart z))
    (hk : Keeps t l m w) (ht : countAt z≤t) :
    Directions w (tableAt z) (chart z) := by
  refine ⟨q.1.retain hk (.inl ?_),q.2.retain hk (.inl ?_)⟩
  · exact (Nat.add_le_add_left (Nat.le_add_right ..) _).trans ht
  · have e : tableAt z + z.val.P.N + points z ≤ t := by
      rw [number,Nat.add_assoc]
      exact ht
    exact e

theorem Installed.advance (q : Installed z rev s m w)
    (hk : Keeps t l w v) (ht : baseAt z≤t) : Installed z rev s m v := by
  have hc := (Nat.le_succ (countAt z)).trans ht
  have ha := (above z).trans hc
  refine ⟨q.work.trans (Region.of_keeps hk ((Nat.le_add_right ..).trans ha)),
    q.flags.left hk ha,directions_left q.paths hk hc,?_⟩
  exact (hk _ (.inl ht)).trans q.count

theorem Installed.commit (q : Installed z rev s m w)
    (hk : z.val.Changed i s w v) (hi : i<13) : z.val.Changed i s m v :=
  ⟨(q.work.lower hi.le).trans hk.region,(Touch.scratch q.work).trans hk.touch⟩

end WideJob
end

end BSV2.RAM.Main.Job
