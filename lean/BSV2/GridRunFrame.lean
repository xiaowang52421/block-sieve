import BSV2.GridRunInput
import BSV2.RAMWarmBridge

/-! A running instance includes its memory, while the visible descriptions of the coefficients and axes depend only on the input registers. Positive volume is needed only in the nonempty branch. -/
namespace BSV2.RAM.GridRun
open Cost Boundary Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Polynomial Finset
noncomputable section

structure Job (p d : ℕ) (b : Family p d) where
  key : b.Index
  m : Mem

namespace Job
variable {p d : ℕ} {b : Family p d}

abbrev P (x : Job p d b) := b.data x.key
abbrev n (x : Job p d b) := x.P.n
abbrev U (x : Job p d b) := x.P.U
abbrev S (x : Job p d b) := x.P.payload
abbrev L (x : Job p d b) := x.P.F
abbrev lanes (x : Job p d b) := x.P.lanes
def packs (x : Job p d b) := chunks x.P.r x.lanes
def layerSize (x : Job p d b) := x.packs * (x.P.N*x.U)
def cold (h : ℕ) (x : Job p d b) := x.S/H x.n^h
abbrev StripeRow (x : Job p d b) :=
  Fin x.packs × Fin x.P.N × Fin x.U → Planes.V (p^(d+1)) x.lanes

theorem size (x : Job p d b) : x.P.Size b.C b.D := b.size x.key
theorem rank_pos (x : Job p d b) : 0 < x.U := b.field.pos x.key
theorem many (x : Job p d b) : 0 < x.P.r :=
  (Nat.pow_pos (by decide : 0<2)).trans_le x.size.many
theorem two (p d : ℕ) [h : Fact p.Prime] : 2 ≤ p^(d+1) :=
  Nat.one_lt_pow (Nat.succ_ne_zero _) h.out.one_lt

def frame (p d : ℕ) (b : Family p d) : Frame (Job p d b) where
  control := ⟨fun _ => 2, fun _ => le_rfl⟩
  words := ⟨fun x => x.n+2,fun _ => Nat.le_add_left ..⟩
  le _ := Nat.le_add_left ..
  mem := Job.m
  regs x := x.P.regs

def warm (p d : ℕ) (b : Family p d) : Allowance (frame p d b) where
  base := ⟨fun x => RAM.limit x.n,fun _ => Nat.le_self_pow (Nat.pow_pos (ell_pos _)).ne' _⟩
  lo _ := Nat.le_self_pow (Nat.pow_pos (ell_pos _)).ne' _
  hi x := x.size.room

abbrev WideJob (p d : ℕ) (b : Family p d) := {x : Job p d b // 0 < x.P.N}

def wideEnv (p d : ℕ) (b : Family p d) : Scope (WideJob p d b) :=
  b.scope.pull (fun z => z.val.key)

def widen (p d : ℕ) (b : Family p d) :
    Link b.scope (wideEnv p d b) (fun z => z.val.key) :=
  b.scope.sub _

def liftTo {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
    (t : Live (frame p d b) Γ (fun y => (u y).val)) {a : X → ℕ} (ha : Wide Γ a) :
    Link (wideEnv p d b) (((warm p d b).view t).openAt ha) u :=
  ⟨⟨fun _ => rfl,t.size,⟨t.slots.slot,fun y i => t.slots.get y i⟩⟩,fun _ => Nat.zero_le _,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩

abbrev ambient (z : WideJob p d b) := b.field.basis z.val.key

namespace WideJob
abbrev axes (z : WideJob p d b) := z.val.P.G
abbrev strideAt (z : WideJob p d b) := z.val.P.F
abbrev clockAt (z : WideJob p d b) := z.val.P.ticks
abbrev rankAt (z : WideJob p d b) := z.val.U
abbrev points (z : WideJob p d b) := z.val.P.N
abbrev code (z : WideJob p d b) := Radix.code z.val.P.keys

theorem number (z : WideJob p d b) : points z = z.val.P.N := rfl
theorem rank_shift (z : WideJob p d b) : z.val.U = rankAt z := rfl
theorem positive (z : WideJob p d b) : 0 < z.val.P.N := z.property
theorem axes_le (z : WideJob p d b) : axes z ≤ 2*H z.val.n := z.val.size.axes
theorem full_size (z : WideJob p d b) : z.val.packs*(points z*z.val.U) = z.val.layerSize := rfl

end WideJob
end Job

end

end BSV2.RAM.GridRun
