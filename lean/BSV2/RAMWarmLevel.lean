import BSV2.GenRunCall
import BSV2.GenAxisKit
import BSV2.GenGroupLimits
import BSV2.GenGridDials
import BSV2.GenSegmentClock
import BSV2.RAMLongSupport

/-! Use the effective per-address bound only while preparing a kernel.
The underlying register frame is still the main component's actual frame. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section

def warm (p d b : ℕ) [Fact p.Prime] : Allowance (frame p d b) where
  base := ⟨fun x => RAM.limit x.n,fun _ =>
    Nat.le_self_pow (Nat.pow_pos (ell_pos _)).ne' _⟩
  lo _ := Nat.le_self_pow (Nat.pow_pos (ell_pos _)).ne' _
  hi x := (limit_small _).trans (x.toCase.pad_le.trans (x.size_le.trans (Nat.le_add_right ..)))

def zero (p d b : ℕ) [Fact p.Prime] : Scope (Job p d b) :=
  (warm p d b).openAt (.const 0)

theorem setup_zero : Setup (zero p d b) p (fun x => x.n) (fun x => x.L) (fun x => x.S) := by
  have h := Bound.identity (zero p d b).control
  have hl : Short (zero p d b).toFrame (fun x => x.L) :=
    h.mono fun x => (Nat.le_succ _).trans x.ok.smooth.2.2
  have he : Short (zero p d b).toFrame (fun x => ell x.n) :=
    h.mono fun _ => Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide : 0<2) (ell_linear _ (by decide : 1≤3)))
  have hs : Wide (zero p d b).toFrame (fun x => x.S) :=
    (Bound.identity (zero p d b).words).mono fun x => x.size_le.trans (Nat.le_add_right ..)
  exact ⟨fun x => x.ok,(Read.reg 47 (hl.larger (zero p d b).le) (fun _ => rfl)).calc,hl,
    (Read.reg 8 hs (fun _ => rfl)).calc,
    (Read.reg 7 (he.larger (zero p d b).le) (fun _ => rfl)).calc⟩

theorem height_short : Short (zero p d b).toFrame (fun x => H x.n) :=
  (Bound.identity (zero p d b).control).mono (fun _ => limit_height _)

theorem height_calc : Calc (zero p d b) (fun x => H x.n) :=
  (Read.reg 6 (height_short.larger (zero p d b).le) (fun _ => rfl)).calc

def connect (t : Live (frame p d b) Γ f) {a : X → ℕ} (ha : Wide Γ a) :
    Link (zero p d b) (((warm p d b).view t).openAt ha) f :=
  ⟨⟨fun _ => rfl,t.size,t.slots⟩,fun _ => Nat.zero_le _,fun _ _ z => (Nat.not_lt_zero _ z).elim⟩

end

end BSV2.RAM.Main.Job
