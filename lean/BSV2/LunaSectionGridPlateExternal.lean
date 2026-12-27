import BSV2.LunaSectionGridPlateStore
import BSV2.GridRunPassRoute

/-! Load, execute, and accumulate the contribution on physical plates. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open Appendix.Product.Machine.Scale (Groups)
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {q : X → Request} {s l loc src dst : X → ℕ} {c : ℕ}
variable {e : ∀ y, AtScale (u y) (q y) (s y) (l y)}
variable {D A₀ : ∀ y, Plate (u y)}

namespace Pass
variable (H : Pass Γ u q s l loc e c)
include H

theorem accumulate (F : Kernel (p^(d+1))) (h : ℕ) (adj : Bool)
    (hc : ∀ y, Capacity F c h (u y))
    (hf : ∀ y, FitsTray (u y) (q y) (s y))
    (hx : Frozen Γ src) (hd : Frozen Γ dst)
    (hi : ∀ y, src y + extent (u y) ≤ loc y)
    (ho : ∀ y, dst y + extent (u y) ≤ loc y)
    (input : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y))
    (old : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Commit (loc y) (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y)
        (A₀ y + portion (u y) (q y) adj (targets (u y) (q y) (s y) (l y)) (D y))) := by
  let : Fact (1<p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt⟩
  refine (H.load_plate F h hx hi input).chain ?_
  intro Y Δ f p' M
  let K := H.advance p' (fun y => (M y).1)
  refine (K.run (D:=fun y => stretch (s (f y)) (q (f y)) (D (f y)))
    F h adj (fun _ => hc _) (fun y => (M y).2)).chain ?_
  intro Z Θ g r R
  let L := K.advance r (fun z => (R z).1)
  have stable z := (Above.trans (M (g z)).1 (R z).1).lower (tray_after ..)
  refine (L.store_plate (D:=fun z => D (f (g z))) (A₀:=fun z => A₀ (f (g z)))
    F h adj (fun _ => hf _) (hd.scope (p'.trans r)) (fun _ => ho _)
    (fun z => hold (old _) (stable z) (ho _)) (fun z => (R z).2)).post ?_
  exact fun z _ hw => ⟨⟨_,stable z,hw.1⟩,hw.2⟩

end Pass
end
end BSV2.RAM.GridRun.Job.WideJob