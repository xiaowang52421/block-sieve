import BSV2.GridRunBuffers
import BSV2.LunaScaleGridUpdate
import BSV2.LunaSpaceGridTourCommit

/-! Composition, weakening, and a single-slot update of a partially initialized buffer configuration. -/
namespace BSV2.RAM.GridRun.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Finset
variable {p d : ℕ} {b : Family p d} {x : Job p d b}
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

section
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
variable {p d : ℕ} {b : Family p d}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {g : Y → X}
variable {u : X → WideJob p d b} {rev : Bool} {j : X → ℕ}
  {C C' C'' : ∀ i, Buffers (u i)} {R S : X → ℕ}

namespace Transition

theorem apply (h : Transition Γ u rev j C C' R)
    (init : ∀ i, Stores (u i) rev (j i) (C i) (Γ.mem i)) :
    Work Γ R (fun i w => Above (baseAt (u i)) (Γ.mem i) w ∧ Stores (u i) rev (j i) (C' i) w) :=
  h (Live.refl Γ) init

theorem scope (h : Transition Γ u rev j C C' R) (v : Live Γ Δ g) :
    Transition Δ (fun y => u (g y)) rev (fun y => j (g y))
      (fun y => C (g y)) (fun y => C' (g y)) (fun y => R (g y)) :=
  fun _ _ _ w init => h (v.trans w) init

theorem seq (h : Transition Γ u rev j C C' R) (k : Transition Γ u rev j C' C'' S) :
    Transition Γ u rev j C C'' (fun i => R i + S i) := by
  intro Y Δ f v init
  refine (h v init).seq ?_
  intro Z Ξ g w H
  refine (k (v.trans w) (fun z => (H z).2)).post ?_
  intro z m hm
  exact ⟨(H z).1.trans hm.1,hm.2⟩

theorem chain (h : Transition Γ u rev j C C' R) (k : Transition Γ u rev j C' C'' R) :
    Transition Γ u rev j C C'' R := by
  intro Y Δ f v init
  exact (h.seq k v init).cost (.const 2) (fun y => by
    change R (f y) + R (f y) + 1 ≤ (R (f y) + 1) * 2
    omega)

end Transition

end

section
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b} {rev : Bool} {j : X → ℕ}
  {C C' C'' : ∀ i, Buffers (u i)} {R S : X → ℕ}

namespace Transition

theorem mono (h : Transition Γ u rev j C C' R) (he : ∀ i, R i ≤ S i) :
    Transition Γ u rev j C C' S := by
  intro Y Δ f v init
  exact (h v init).mono (fun i => he (f i))

theorem congr (h : Transition Γ u rev j C C' R) (he : ∀ i, C' i = C'' i) :
    Transition Γ u rev j C C'' R := by
  have e : C' = C'' := funext he
  subst C''
  exact h

theorem weaken (h : Transition Γ u rev j C C' R)
    (he : ∀ i k, k < 8 → ∀ D, C'' i k = some D → C' i k = some D) :
    Transition Γ u rev j C C'' R := by
  intro Y Δ f v init
  refine (h v init).post ?_
  intro i w hw
  exact ⟨hw.1,hw.2.1,fun k hk D hd => hw.2.2 k hk D (he (f i) k hk D hd)⟩

theorem skip : Transition Γ u rev j C C (fun _ => 0) := by
  intro Y Δ f v init
  exact Work.skip (fun i => ⟨⟨0,Keeps.refl _ _ _⟩,init i⟩)

end Transition

end

section
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Finset
variable {p d : ℕ} {b : Family p d}
variable {z : WideJob p d b} {rev : Bool} {j k : ℕ} {m w : Mem}
variable {C : Buffers z} {D : Plate z}

theorem Stores.write (h : Stores z rev j C m) (hk : k < 8)
    (step : Updating z (slotAt z k) (tempAt z) D m w) :
    Above (baseAt z) m w ∧ Stores z rev j (putAt C k D) w := by
  have hs := slotAt_before_flags z hk
  have ht : slotAt z k ≤ tempAt z := (Nat.le_add_right ..).trans (hs.trans (flagsAt_le_tempAt z))
  obtain ⟨n,hn⟩ := step.1.stay ht
  refine ⟨Above.of_keeps hn (baseAt_le_slotAt z k),h.1.advance hk step.1,?_⟩
  intro i hi D' hD'
  by_cases he : i = k
  · subst i
    simp only [putAt,↓reduceIte,Option.some.injEq] at hD'
    subst D'
    exact step.2
  · have old : C i = some D' := by simpa only [putAt,he,↓reduceIte] using hD'
    exact step.1.preserve (h.2 i hi D' old)
      ((slotAt_before_flags z hi).trans (flagsAt_le_tempAt z)) (slotAt_separate z he)

theorem Transition.put {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
    {rev : Bool} {j R : X → ℕ} {C : ∀ i, Buffers (u i)} {D : ∀ i, Plate (u i)}
    {k : ℕ} (hk : k < 8)
    (run : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ i, Stores (u (f i)) rev (j (f i)) (C (f i)) (Δ.mem i)) →
      Work Δ (fun i => R (f i)) (fun i w =>
        Updating (u (f i)) (slotAt (u (f i)) k) (tempAt (u (f i))) (D (f i)) (Δ.mem i) w)) :
    Transition Γ u rev j C (fun i => putAt (C i) k (D i)) R := by
  intro Y Δ f t h
  exact (run t h).post fun i _ hw => (h i).write hk hw


end

end WideJob
end

end BSV2.RAM.GridRun.Job
