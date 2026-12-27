import BSV2.RAMWarmLevel

/-! Freeze the generated schedule on large jobs, so every subsequent
call uses the same matching and synchronization. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section

def FitsGrid (x : Job p d b) := 2^(3*ell x.n^8) ≤ x.P.N
abbrev WideJob (p d b : ℕ) [Fact p.Prime] := {x : Job p d b // x.FitsGrid}

def wideEnv (p d b : ℕ) [Fact p.Prime] : Scope (WideJob p d b) :=
  (zero p d b).pull Subtype.val

def widen (p d b : ℕ) [Fact p.Prime] :
    Link (zero p d b) (wideEnv p d b) Subtype.val :=
  (zero p d b).sub Subtype.val

theorem settings : Setup (wideEnv p d b) p (fun x => x.val.n)
    (fun x => x.val.L) (fun x => x.val.S) :=
  setup_zero.scope (widen p d b)

theorem kit :
    let h := settings (p:=p) (d:=d) (b:=b)
    Bundle.Kit (h.field d) (fun x => (h.design 0 x).moduliList.length)
      (fun x => (h.design d x).layout.N) (fun x => x.val.L+1) (fun x => tickCount x.val.n)
      (fun x => (h.design d x).moduli) (fun x => (h.design d x).data.F) := by
  intro h
  exact h.kit d (height_calc.scope (widen p d b)) ((widen p d b).short height_short)
    (fun x => x.property)

theorem clock_short : Short (wideEnv p d b).toFrame (fun x => tickCount x.val.n) := by
  have he := (((widen p d b).short height_short).add (.const 1)).mono
    (g:=fun x => ell x.val.n) (fun _ => ell_le_height _)
  exact ((Bound.const 1920).mul ((he.raised 3).add (.const 1))).add (.const 489)

end

end BSV2.RAM.Main.Job
