import BSV2.LunaRateWorkspaceBase

/-! Surjective schedules can only use unit diagonal scalings. -/
namespace BSV2.Sync
variable {E X : Type} [CommRing E] {d : ℕ}

def Match.undo (M : Match X) (x : X → E) (i : X) := x i - read x (M.get i)

theorem Match.undo_act (M : Match X) (x : X → E) : M.undo (M.act x) = x := by
  funext i
  cases hi : M.get i with
  | none => simp [Match.undo, Match.act, hi]
  | some j => simp [Match.undo, Match.act, hi, M.free i j hi]

theorem Match.act_injective (M : Match X) : Function.Injective (M.act (E:=E)) := by
  intro x y h
  simpa only [M.undo_act] using congrArg M.undo h

theorem Tick.scale_unit (A : Tick E X) (hs : Function.Surjective A.act) (i : X) :
    IsUnit (A.scale i) := by
  obtain ⟨x,hx⟩ := hs (A.combine.act (fun _ => 1))
  have hh : A.first x = (fun _ => 1) := A.combine.act_injective hx
  exact isUnit_iff_exists_inv.mpr ⟨x (A.src i),congrFun hh i⟩

theorem Tick.act_injective_of_units (A : Tick E X) (hu : ∀ i, IsUnit (A.scale i)) :
    Function.Injective A.act := by
  intro x y h
  have hh : A.first x = A.first y := A.combine.act_injective h
  funext j
  have he := congrFun hh (A.src.symm j)
  change A.scale (A.src.symm j) * x (A.src (A.src.symm j)) =
    A.scale (A.src.symm j) * y (A.src (A.src.symm j)) at he
  simp only [Equiv.apply_symm_apply] at he
  obtain ⟨u,hu'⟩ := hu (A.src.symm j)
  have he' := congrArg (fun z : E => (↑(u⁻¹) : E)*z) he
  simpa [← mul_assoc, ← hu'] using he'

theorem run_units_of_surjective (P : ℕ → Tick E X) (d : ℕ)
    (hs : Function.Surjective (run P d)) : ∀ i < d, ∀ j, IsUnit ((P i).scale j) := by
  induction d with
  | zero => intro i hi; exact (Nat.not_lt_zero _ hi).elim
  | succ d ih =>
    have ht : Function.Surjective (P d).act := by
      intro y
      obtain ⟨x,hx⟩ := hs y
      exact ⟨run P d x,hx⟩
    have hu := (P d).scale_unit ht
    have hj := (P d).act_injective_of_units hu
    have hp : Function.Surjective (run P d) := by
      intro y
      obtain ⟨x,hx⟩ := hs ((P d).act y)
      exact ⟨x,hj hx⟩
    intro i hi j
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact ih hp i hi j
    · exact hu j

def UnitDepth (d : ℕ) (f : Endo E X) : Prop :=
  ∃ P, run P d = f ∧ ∀ i < d, ∀ j, IsUnit ((P i).scale j)

theorem Depth.toUnit {f : Endo E X} (h : Depth d f) (hs : Function.Surjective f) :
    UnitDepth d f := by
  obtain ⟨P,hP⟩ := h
  exact ⟨P,hP,run_units_of_surjective P d (hP.symm ▸ hs)⟩

def UnitSpace (d c : ℕ) (f : Endo E X) : Prop :=
  ∀ (W : Type) [Fintype W], c ≤ Fintype.card W → ∀ j : X ↪ W, UnitDepth d (onEmbed j f)

end BSV2.Sync
