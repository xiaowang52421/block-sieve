import BSV2.LunaReachGridMarks
import BSV2.LunaSelectGridEnumCore

/-! Generated scalar values can be held in a register while updates use the
separate workspace above the bitmap. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
variable {u : X → WideJob p d b} {dst loc R R' a : X → ℕ}
variable {S : ∀ y, Finset (AddressAt (u y))} {P : X → Mem → Prop}
variable {m w : Mem}

theorem Commit.of_above {r t l : ℕ} (h : Above r m w) : Commit r t l m w :=
  ⟨_,h,Keeps.refl _ _ _⟩

theorem Generated.run (h : Generated Γ u a) (hr : Quick Γ loc) (R : X → ℕ) :
    Scaled Γ (fun y => limit (u y).val.n) R
      (fun y w => Above (loc y) (Γ.mem y) w ∧ w (loc y)=a y) := by
  obtain ⟨k,q⟩ := h (.refl Γ) hr
  exact ⟨k,q.mono fun _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)⟩

theorem Generated.bind (gen : Generated Γ u a)
    (hl : Frozen Γ loc) (ha : Wide Γ a)
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Above (loc (f y)) (Γ.mem (f y)) (Δ.mem y)) →
      Frozen Δ (fun y => a (f y)) →
      Scaled Δ (fun y => limit (u (f y)).val.n) (fun y => R (f y)) (fun y => P (f y))) :
    Scaled Γ (fun y => limit (u y).val.n) R P := by
  refine (gen.run (hl (.refl _)) R).chain (fun _ => Nat.pow_pos (by decide)) ?_
  intro Y Δ f t G
  have read := (hl t).read (fun y => (G y).2) (t.wide ha)
  obtain ⟨k,h⟩ := next (t.trans (Δ.extend (fun y => a (f y))).live) (fun y => (G y).1)
    (Frozen.reg 0 read.wide fun _ => rfl)
  exact ⟨k,Work.save read h⟩

theorem flags_above {N d l : ℕ} {S : Finset (Fin N)}
    (h : Flags m d S) (hr : Above l m w) (he : d+N ≤ l) : Flags w d S :=
  fun i => (hr.read ((Nat.add_lt_add_left i.isLt d).trans_le he)).trans (h i)

theorem MarksSet.bind (gen : Generated Γ u a) (hl : Frozen Γ loc)
    (hd : ∀ y, dst y + points (u y) ≤ loc y) (ha : Wide Γ a)
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Commit (loc (f y)) (dst (f y)) (points (u (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      Frozen Δ (fun y => a (f y)) →
      MarksSet Δ (fun y => u (f y)) (fun y => dst (f y)) (fun y => loc (f y))
        (fun y => R (f y)) (fun y => S (f y))) :
    MarksSet Γ u dst loc R S := by
  intro Y Δ f t A H
  refine (gen.scope t).bind (hl.scope t) (t.wide ha) ?_
  intro Z Θ g r G read
  have K := next (t.trans r) (fun y => (H (g y)).1.trans (.of_above (G y))) read
  have s := K (.refl _) (fun y => A (g y))
    (fun y => ⟨Commit.refl _ _ _ _,flags_above (H (g y)).2 (G y) (hd _)⟩)
  exact s.post fun y _ hw => ⟨(Commit.of_above (G y)).trans hw.1,hw.2⟩

theorem MarksSet.cost (k c : ℕ) (h : MarksSet Γ u dst loc R S)
    (he : ∀ y, R y+1 ≤ c*((R' y+1)*limit (u y).val.n^k)) : MarksSet Γ u dst loc R' S :=
  fun _ _ _ t A H => (h t A H).cost (c:=c) (k:=k) (fun _ => he _)

end
end BSV2.RAM.GridRun.Job.WideJob
