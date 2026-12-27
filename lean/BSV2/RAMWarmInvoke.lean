import BSV2.RAMWarmChosen
import BSV2.GenGroupCompile

/-! Compose generation with the hot-loop frame. A fresh table at any
computed base needs one power of the setup limit and no earlier memory. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section

variable {u : X → WideJob p d b}
  {loc a c r : X → ℕ}

def liftTo (t : Live (frame p d b) Γ (fun z => (u z).val)) (hl : Wide Γ loc) :
    Link (wideEnv p d b) (((warm p d b).view t).openAt hl) u :=
  ⟨⟨fun _ => rfl,t.size,⟨t.slots.slot,t.slots.get⟩⟩,fun _ => Nat.zero_le _,fun _ _ z => (Nat.not_lt_zero _ z).elim⟩

variable [Fact (1<p^(d+1))]

theorem prepare_segment (t : Live (frame p d b) Γ (fun z => (u z).val))
    (hl : Quick Γ loc) (ha : Frozen Γ a) (hc : Frozen Γ c) (hr : Frozen Γ r)
    (hv : ∀ z, r z<186*tickCount (u z).val.n) :
    ∃ k, Work Γ (fun z => limit (u z).val.n^k) (fun z w =>
      Keeps (loc z) (limit (u z).val.n^k) (Γ.mem z) w ∧
      (kit (p:=p) (d:=d) (b:=b)).Written (u z) (a z) (c z) (r z) (loc z) w) := by
  let h := kit (p:=p) (d:=d) (b:=b)
  let L := (warm p d b).view t
  have e := liftTo (u:=u) t hl.wide
  have q := h.compile settings.period (settings.smooth.add (.const 1)) clock_short e
    (L.read hl.wide ha).calc (L.read hl.wide hc).calc (L.read hl.wide hr).calc hv
  exact L.execute hl q

end

end BSV2.RAM.Main.Job
