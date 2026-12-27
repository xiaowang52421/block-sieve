import BSV2.LunaReachGridMarkStore

/-! Traverse all candidates and union their marked addresses, charging each visit. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Finset
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {dst loc len : X → ℕ}
variable {K : ∀ y, Fin (len y) → Finset (AddressAt (u y))}
  {U : ∀ y, Fin (len y) → ℕ}

theorem MarkingSet.trans {z : WideJob p d b} {d₀ l : ℕ} {A B : Finset (AddressAt z)}
    {m w w' : Mem} (h : MarkingSet z d₀ l A m w) (k : MarkingSet z d₀ l B w w') :
    MarkingSet z d₀ l B m w' := ⟨h.1.trans k.1,k.2⟩

set_option maxHeartbeats 1000000 in
theorem MarksSet.biUnion (hn : Frozen Γ len)
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Commit (loc (f y)) (dst (f y)) (points (u (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      ∀ i : ∀ y, Fin (len (f y)), Frozen Δ (fun y => (i y).val) →
      MarksSet Δ (fun y => u (f y)) (fun y => dst (f y)) (fun y => loc (f y))
        (fun y => U (f y) (i y)) (fun y => K (f y) (i y))) :
    MarksSet Γ u dst loc (fun y => ∑ i, (U y i + 1)) (fun y => univ.biUnion (K y)) := by
  intro Y Δ f t A hs
  let V y i := if h : i < len (f y) then U (f y) ⟨i,h⟩ else 0
  let B y i := if h : i < len (f y) then K (f y) ⟨i,h⟩ else ∅
  let I y j := MarkingSet (u (f y)) (dst (f y)) (loc (f y))
    (A y ∪ (range j).biUnion (B y)) (Δ.mem y)
  have init y : I y 0 (Δ.mem y) := by
    dsimp only [I]
    rw [range_zero,biUnion_empty,union_empty]
    exact ⟨Commit.refl _ _ _ _,(hs y).2⟩
  have step : Scaled.Step Δ (fun y => limit (u (f y)).val.n) (fun y => len (f y)) I V := by
    intro Z Θ g r i ci hi H
    let k z : Fin (len (f (g z))) := ⟨_,hi z⟩
    have N := next (t.trans r) (fun z => (hs (g z)).1.trans (H z).1) k ci
    have W := N (.refl Θ)
      (fun z => A (g z) ∪ (range (i z)).biUnion (B (g z)))
      (fun z => ⟨Commit.refl _ _ _ _,(H z).2⟩)
    refine (W.mono (S:=fun z => V (g z) (i z)) ?_).post ?_
    · intro z
      simp only [V,k,hi z,↓reduceDIte,Function.comp_apply,id_eq,le_refl]
    intro z w hw
    dsimp only [I]
    rw [range_add_one,biUnion_insert]
    have he : B (g z) (i z) = K (f (g z)) (k z) := by simp [B,hi z,k]
    rw [he]
    have he' : A (g z) ∪ (K (f (g z)) (k z) ∪ (range (i z)).biUnion (B (g z))) =
        (A (g z) ∪ (range (i z)).biUnion (B (g z))) ∪ K (f (g z)) (k z) := by ac_rfl
    rw [he']
    exact (H z).trans hw
  have L y : 0 < limit (u (f y)).val.n := Nat.pow_pos (by decide)
  refine ((Scaled.walk (hn t) L init step).mono ?_).post ?_
  · intro y
    rw [← Fin.sum_univ_eq_sum_range]
    exact le_of_eq (sum_congr rfl fun i _ => by simp only [V,i.isLt,↓reduceDIte])
  intro y w h
  have he : (range (len (f y))).biUnion (B y) = univ.biUnion (K (f y)) := by
    ext a
    simp only [mem_biUnion,mem_range,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,ha⟩
      exact ⟨⟨i,hi⟩,by simpa [B,hi] using ha⟩
    rintro ⟨i,ha⟩
    exact ⟨i.val,i.isLt,by simpa [B,i.isLt] using ha⟩
  dsimp only [I] at h
  rw [he] at h
  exact h

end
end BSV2.RAM.GridRun.Job.WideJob


