import BSV2.LunaScaleGridSpace
import BSV2.LunaScaleGridTest
import BSV2.LunaScaleGridPlate

/-! Update one physical matrix coordinate using its generated coefficient. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit
noncomputable section
variable {p d : ℕ} {b : Family p d} [hp : Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {src dst loc : X → ℕ} {D : ∀ i, Plate (u i)}
variable {M : ∀ i, MapAt (u i)} {x y : ∀ i, AddressAt (u i)}
theorem EdgeSpace.coordinate (E : EdgeSpace Γ u src dst loc D)
    (adj : Bool) (e : Entries Γ u M x y)
    (hx : Frozen Γ (fun i => (code (u i) (x i)).val))
    (hy : Frozen Γ (fun i => (code (u i) (y i)).val))
    (j k : ∀ i, Fin (rankAt (u i)))
    (hj : Frozen Γ (fun i => (j i).val)) (hk : Frozen Γ (fun i => (k i).val)) :
    Accrues Γ u dst loc (fun i => (u i).val.packs)
      (fun i => edgePlateStep adj (u i) (M i) (D i) (x i) (y i) (j i) (k i)) := by
  let c i := M i (y i,j i) (x i,k i)
  have gen : Generated Γ u (fun i => (c i).val) := e (.refl Γ) j k hj hk
  refine Accrues.bind gen E.temp E.hi (scalar_fits Γ c) ?_
  intro Y Δ f t h hc
  have L := E.scope t h
  cases adj
  · exact L.add (fun i => x (f i)) (fun i => y (f i)) (fun i => j (f i))
      (fun i => k (f i)) (fun i => c (f i)) (hx.scope t) (hy.scope t)
      (hj.scope t) (hk.scope t) hc
  exact L.add (fun i => y (f i)) (fun i => x (f i)) (fun i => k (f i))
    (fun i => j (f i)) (fun i => c (f i)) (hy.scope t) (hx.scope t)
    (hk.scope t) (hj.scope t) hc

end
end BSV2.RAM.GridRun.Job.WideJob
