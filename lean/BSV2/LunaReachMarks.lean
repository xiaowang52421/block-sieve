import BSV2.RAMEdgeGuard
import BSV2.RAMBatchBitmap

/-! A compositional bitmap update preserves the current prefix and records a set of new addresses. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Finset
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y}
variable {u : X → WideJob p d b} {dst loc R R' : X → ℕ}
variable {S D A₀ : ∀ y, Finset (AddressAt (u y))}

def MarkingSet (z : WideJob p d b) (dst loc : ℕ)
    (A : Finset (AddressAt z)) (m w : Mem) :=
  Commit loc dst (points z) m w ∧ Flags w dst (A.map (code z).toEmbedding)

def MarksSet (Γ : Frame X) (u : X → WideJob p d b) (dst loc R : X → ℕ)
    (S : ∀ y, Finset (AddressAt (u y))) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ A : ∀ y, Finset (AddressAt (u (f y))),
    (∀ y, MarkingSet (u (f y)) (dst (f y)) (loc (f y)) (A y) (Γ.mem (f y)) (Δ.mem y)) →
    Scaled Δ (fun y => limit (u (f y)).val.n) (fun y => R (f y))
      (fun y w => MarkingSet (u (f y)) (dst (f y)) (loc (f y))
        (A y ∪ S (f y)) (Δ.mem y) w)

theorem MarksSet.apply (h : MarksSet Γ u dst loc R S)
    (ha : ∀ y, Flags (Γ.mem y) (dst y) ((A₀ y).map (code (u y)).toEmbedding)) :
    Scaled Γ (fun y => limit (u y).val.n) R
      (fun y w => MarkingSet (u y) (dst y) (loc y) (A₀ y ∪ S y) (Γ.mem y) w) :=
  h (.refl Γ) A₀ (fun y => ⟨Commit.refl _ _ _ _,ha y⟩)

theorem MarksSet.congr (h : MarksSet Γ u dst loc R S) (e : ∀ y, S y = D y) :
    MarksSet Γ u dst loc R D := (funext e : S = D) ▸ h

theorem MarksSet.mono (h : MarksSet Γ u dst loc R S) (e : ∀ y, R y ≤ R' y) :
    MarksSet Γ u dst loc R' S :=
  fun _ _ _ t A q => (h t A q).mono fun _ => e _

end
end BSV2.RAM.Main.Job.WideJob
