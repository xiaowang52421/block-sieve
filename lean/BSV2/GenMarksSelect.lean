import BSV2.GenMarksScale

/-! Test exactly the first qualifying scale, without double-counting addresses that qualify at more than one scale. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Grid.Clock Grid.Clock.Mirror Sync Tensor SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {m n : A → ℕ} {J : A → Type} {D : Book Γ J}
  {i : ∀ x, J x} {M : ∀ x, Match (J x)}

variable {w : A → ℕ → ℤ} {a r j l : A → ℕ} {neg : A → Bool}
variable {β : A → ℕ}
variable {I : ∀ x, Fin (m x) → Type}
  {W : ∀ x i, I x i → ℤ} {Y : ∀ x, Address (I x)}

theorem least_iff {G u e b : ℕ} {K : Fin G → Type}
    (w : ∀ i, K i → ℤ) (v : Address K) (hu : 1≤u) :
    firstScale w e b v=u ↔ u ∈ scales w e b v ∧ ¬ ∃ j<u, j ∈ scales w e b v := by
  constructor
  · intro h
    have hs : (scales w e b v).Nonempty := by
      by_contra z
      rw [firstScale,dite_eq_right z] at h
      omega
    exact ⟨h ▸ firstScale_mem w v hs,fun ⟨_,hj,he⟩ => hj.not_ge (h ▸ firstScale_min w v he)⟩
  rintro ⟨hm,hl⟩
  exact le_antisymm (firstScale_min w v hm)
    (le_of_not_gt fun lt => hl ⟨_,lt,firstScale_mem w v ⟨_,hm⟩⟩)

variable [∀ x i, Fintype (I x i)]

theorem Marks.assigned_row (h : Marks Γ m (fun x => axisValue (W x) (Y x)))
    (cl : Calc Γ l) (cb : Calc Γ β) (sb : Short Γ.toFrame β) (hl : ∀ x, 0<l x)
    (ca : Calc Γ a) (ha : ∀ x, a x ∈ validScales (m x) (l x) (β x)) :
    Detect Γ (fun x => Y x ∈ assigned (W x) (l x) (β x) (a x)) := by
  have hr x := (mem_validScales.mp (ha x)).1.2
  have hw x := validScale_length (ha x)
  have sa : Short Γ.toFrame a :=
    h.small.mono fun x => Nat.lt_two_pow_self.le.trans (hw x)
  have earlier : Detect Γ (fun x => ∃ j<a x, j ∈ scales (W x) (l x) (β x) (Y x)) := by
    apply ca.some sa
    intro B Δ f t j cj hj
    exact (h.scope t).qualifies (cl.scope t) (cb.scope t) (t.short sb) (fun _ => hl _)
      cj (fun y => (hj y).le.trans (hr _))
      (fun y => (Nat.pow_le_pow_right (by decide) (hj y).le).trans (hw _))
  apply ((h.full cb).and ((h.qualifies cl cb sb hl ca hr hw).and earlier.neg)).congr
  intro x
  rw [mem_assigned,total_score,least_iff _ _ (mem_validScales.mp (ha x)).1.1]

end BSV2.RAM.Gen
