import BSV2.RAMEdgeUpdate

/-! Use a single accumulating loop for input addresses, candidate codes and coordinate pairs. Every failed candidate pays for its visit. -/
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
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}
variable {D A₀ B : ∀ y, Plate (u y)} {R S len : X → ℕ}

variable {K : ∀ y, Fin (len y) → Plate (u y)}
    {U : ∀ y, Fin (len y) → ℕ}

theorem Accrues.sum (hn : Frozen Γ len)
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Commit (loc (f y)) (dst (f y)) (extent (u (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      ∀ i : ∀ y, Fin (len (f y)), Frozen Δ (fun y => (i y).val) →
      Accrues Δ (fun y => u (f y)) (fun y => dst (f y)) (fun y => loc (f y))
        (fun y => U (f y) (i y)) (fun y => K (f y) (i y))) :
    Accrues Γ u dst loc (fun y => ∑ i, (U y i+1)) (fun y => ∑ i, K y i) := by
  intro Y Δ f t A hs
  let V y i := if h : i<len (f y) then U (f y) ⟨i,h⟩ else 0
  let B y i := if h : i<len (f y) then K (f y) ⟨i,h⟩ else 0
  let I y j := Updating (u (f y)) (dst (f y)) (loc (f y))
    (A y + ∑ i ∈ range j, B y i) (Δ.mem y)
  have init y : I y 0 (Δ.mem y) := by
    dsimp only [I]
    rw [range_zero,sum_empty,add_zero]
    exact ⟨Commit.refl _ _ _ _,(hs y).2⟩
  have step : Scaled.Step Δ (fun y => limit (u (f y)).val.n) (fun y => len (f y)) I V := by
    intro Z Θ g r i ci hi H
    let k z : Fin (len (f (g z))) := ⟨_,hi z⟩
    have N := next (t.trans r) (fun z => (hs (g z)).1.trans (H z).1) k ci
    have W := N (.refl Θ)
      (fun z => A (g z) + ∑ a ∈ range (i z), B (g z) a)
      (fun z => ⟨Commit.refl _ _ _ _,(H z).2⟩)
    refine (W.mono (S:=fun z => V (g z) (i z)) ?_).post ?_
    · intro z
      simp only [V,k,hi z,↓reduceDIte,Function.comp_apply,id_eq,le_refl]
    intro z w hw
    dsimp only [I]
    rw [sum_range_succ,← add_assoc]
    unfold B
    rw [dite_eq_left (hi z)]
    exact (H z).trans hw
  have L y : 0 < limit (u (f y)).val.n := Nat.pow_pos (by decide)
  refine ((Scaled.walk (hn t) L init step).mono ?_).post ?_
  · intro y
    rw [← Fin.sum_univ_eq_sum_range]
    exact le_of_eq (sum_congr rfl fun i _ => by simp only [V,i.isLt,↓reduceDIte])
  intro y w h
  dsimp only [I] at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa only [B,Fin.isLt,↓reduceDIte] using h

end WideJob
end

end BSV2.RAM.Main.Job
