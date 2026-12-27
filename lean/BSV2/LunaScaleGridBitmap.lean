import BSV2.LunaScaleGridRead

/-! A bitmap remains available across disjoint grid updates. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit
noncomputable section
variable {p d : ℕ} {b : Family p d} {X Y : Type}
variable {Γ : Frame X} {Δ : Frame Y} {g : Y → X}
variable {u : X → WideJob p d b} {addr dst size loc : X → ℕ}
variable {U : ∀ y, Finset (AddressAt (u y))}
structure Bitmap (Γ : Frame X) (u : X → WideJob p d b) (addr dst size loc : X → ℕ)
    (U : ∀ i, Finset (AddressAt (u i))) : Prop where
  base : Frozen Γ addr
  lower : ∀ i, addr i + points (u i) ≤ loc i
  sep : ∀ i, Separate (addr i) (points (u i)) (dst i) (size i)
  stored : ∀ i, Flags (Γ.mem i) (addr i) ((U i).map (code (u i)).toEmbedding)

theorem Bitmap.scope (A : Bitmap Γ u addr dst size loc U) (t : Live Γ Δ g)
    (h : ∀ i, Commit (loc (g i)) (dst (g i)) (size (g i)) (Γ.mem (g i)) (Δ.mem i)) :
    Bitmap Δ (fun i => u (g i)) (fun i => addr (g i)) (fun i => dst (g i))
      (fun i => size (g i)) (fun i => loc (g i)) (fun i => U (g i)) :=
  ⟨A.base.scope t,fun _ => A.lower _,fun _ => A.sep _,
    fun i => flags_commit (A.stored _) (A.lower _) (A.sep _) (h i)⟩

theorem Bitmap.test (A : Bitmap Γ u addr dst size loc U) {a : ∀ i, Fin (points (u i))}
    (ha : Frozen Γ (fun i => (a i).val)) :
    Test Γ (fun i => (code (u i)).symm (a i) ∈ U i) :=
  flags_code_test (u:=u) (S:=U) (x:=fun i => (code (u i)).symm (a i))
    A.base (point_frozen (a:=a) ha) A.stored

end
end BSV2.RAM.GridRun.Job.WideJob
