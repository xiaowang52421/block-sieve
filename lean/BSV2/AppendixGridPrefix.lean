import BSV2.AppendixGridAction

/-! Scans by numeric key. All three counts below are descriptions of
memory invariants. Their actual construction uses linear prefix passes.
A key range may have gaps. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Prefix
open Finset
variable {X : Type} {f w : X → ℕ} {s : Finset X} {i N : ℕ} {x y : X}

def earlier (s : Finset X) (f : X → ℕ) (i : ℕ) :=
  s.filter fun x => f x < i

def mass (s : Finset X) (f w : X → ℕ) (i : ℕ) :=
  ∑ x ∈ earlier s f i, w x

def count (s : Finset X) (f : X → ℕ) (i : ℕ) := (earlier s f i).card

theorem as_mass (s : Finset X) (f : X → ℕ) (i : ℕ) :
    count s f i = mass s f (fun _ => 1) i := by simp [count,mass]

theorem begin_mass (s : Finset X) (f w : X → ℕ) : mass s f w 0 = 0 := by
  simp [mass,earlier]

theorem begin_count (s : Finset X) (f : X → ℕ) : count s f 0 = 0 := by
  simp [count,earlier]

theorem end_mass (h : ∀ x, f x < N) (s : Finset X) (w : X → ℕ) :
    mass s f w N = ∑ x ∈ s, w x := by
  unfold mass earlier
  rw [filter_true_of_mem (fun x _ => h x)]

theorem end_count (h : ∀ x, f x < N) (s : Finset X) : count s f N = s.card := by
  rw [as_mass,end_mass h]
  simp

theorem mono (h : i ≤ N) (s : Finset X) (f w : X → ℕ) :
    mass s f w i ≤ mass s f w N := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => Nat.zero_le _)
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans_le h⟩

theorem max_mass (s : Finset X) (f w : X → ℕ) (i : ℕ) :
    mass s f w i ≤ ∑ x ∈ s, w x :=
  sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)

theorem max_count (s : Finset X) (f : X → ℕ) (i : ℕ) :
    count s f i ≤ s.card := card_le_card (filter_subset ..)

theorem step (hf : Function.Injective f) (hx : x ∈ s) (w : X → ℕ) :
    mass s f w (f x+1) = mass s f w (f x) + w x := by
  classical
  have he : earlier s f (f x+1) = insert x (earlier s f (f x)) := by
    ext y
    simp only [earlier,mem_filter,mem_insert]
    rw [Nat.lt_succ_iff,le_iff_lt_or_eq,hf.eq_iff]
    by_cases h : y=x
    · subst y
      simp [hx]
    · simp [h]
  rw [mass,he,sum_insert (by simp [earlier]),add_comm]
  rfl

theorem unit_step (hf : Function.Injective f) (hx : x ∈ s) :
    count s f (f x+1) = count s f (f x)+1 := by
  simp only [as_mass,step hf hx]

theorem gap (h : ∀ x ∈ s, f x ≠ i) (w : X → ℕ) :
    mass s f w (i+1) = mass s f w i := by
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [earlier,mem_filter]
  exact and_congr_right fun hx => by have := h x hx;omega

theorem skip (h : ∀ x ∈ s, f x ≠ i) : count s f (i+1) = count s f i := by
  rw [as_mass,as_mass,gap h]

theorem disjoint (hf : Function.Injective f) (hx : x ∈ s)
    (h : f x < f y) (w : X → ℕ) :
    mass s f w (f x) + w x ≤ mass s f w (f y) :=
  (step hf hx w).symm.le.trans (mono h _ _ _)

theorem fits (hf : Function.Injective f) (hx : x ∈ s) (w : X → ℕ) :
    mass s f w (f x)+w x ≤ ∑ z ∈ s, w z :=
  (step hf hx w).symm.le.trans (max_mass ..)

theorem lt_card (hf : Function.Injective f) (hx : x ∈ s) :
    count s f (f x) < s.card :=
  (unit_step hf hx).symm.le.trans (max_count ..)

theorem inject (hf : Function.Injective f) (hx : x ∈ s) (hy : y ∈ s)
    (h : count s f (f x) = count s f (f y)) : x=y := by
  rcases lt_trichotomy (f x) (f y) with h'|h'|h'
  · have he := disjoint hf hx h' (fun _ => 1)
    rw [as_mass,as_mass] at h
    omega
  · exact hf h'
  · have he := disjoint hf hy h' (fun _ => 1)
    rw [as_mass,as_mass] at h
    omega

def rank (s : Finset X) (f : X → ℕ) (hf : Function.Injective f) (x : ↥s) : Fin s.card :=
  ⟨count s f (f x.val),lt_card hf x.property⟩

theorem bijective (s : Finset X) (hf : Function.Injective f) :
    Function.Bijective (rank s f hf) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun x y e => Subtype.ext (inject hf x.property y.property (congrArg Fin.val e)),
    by simp⟩

end BSV2.Appendix.Gen.Emit.Grid.Prefix
