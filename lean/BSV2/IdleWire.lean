import BSV2.PowerEff

/-! Add a passive wire to a fixed-size gate. In the tensor power, one
independent transform is applied for each subset of active coordinates. -/
namespace BSV2.Kernel
open Matrix Finset Appendix
variable {R X : Type} [CommRing R] {t : ℕ}

def padded (A : Matrix X X R) : Matrix (Option X) (Option X) R :=
  Matrix.of fun y x => match y,x with
    | none,none => 1
    | some i,some j => A i j
    | _,_ => 0

abbrev Patterns (t : ℕ) (X : Type) := Σ s : Finset (Fin t), ↥s → X

def spread (s : Finset (Fin t)) (x : ↥s → X) (i : Fin t) : Option X :=
  if h : i ∈ s then some (x ⟨i,h⟩) else none

def active (x : Columns t (Option X)) := univ.filter fun i => (x i).isSome

theorem active_eq (s : Finset (Fin t)) (x : ↥s → X) :
    active (spread s x) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [active,spread,h]

def flatten (u : Patterns t X) := spread u.1 u.2

theorem flat_inj : Function.Injective (flatten (t:=t) (X:=X)) := by
  rintro ⟨s,x⟩ ⟨r,y⟩ h
  have he := congrArg active h
  simp only [flatten,active_eq] at he
  subst r
  have hf : x = y := by
    funext i
    have hg := congrFun h i.val
    simpa only [flatten,spread,dite_eq_left i.property,Option.some.injEq] using hg
  rw [hf]

theorem flat_surj : Function.Surjective (flatten (t:=t) (X:=X)) := by
  intro x
  let s := active x
  let w (i : ↥s) := (x i.val).get (mem_filter.mp i.property).2
  refine ⟨⟨s,w⟩,?_⟩
  funext i
  simp only [flatten,spread]
  split
  next h =>
    exact Option.some_get _
  next h =>
    symm
    cases he : x i
    · rfl
    · exact (h (mem_filter.mpr ⟨mem_univ _,by simp [he]⟩)).elim

noncomputable def flattenEquiv (t : ℕ) (X : Type) : Patterns t X ≃ Columns t (Option X) :=
  Equiv.ofBijective flatten ⟨flat_inj,flat_surj⟩

theorem cross_zero (A : Matrix X X R) {s r : Finset (Fin t)} (h : s ≠ r)
    (y : ↥s → X) (x : ↥r → X) :
    power (padded A) t (spread s y) (spread r x) = 0 := by
  by_contra ha
  apply h
  ext i
  have hne : padded A (spread s y i) (spread r x i) ≠ 0 :=
    fun hz => ha (prod_eq_zero (mem_univ i) hz)
  by_cases hs : i ∈ s <;> by_cases hr : i ∈ r <;> simp_all [padded,spread]

def onSubset (A : Matrix X X R) (s : Finset (Fin t)) : Matrix (↥s → X) (↥s → X) R :=
  Matrix.of fun y x => ∏ i : ↥s, A (y i) (x i)

theorem padded_on (A : Matrix X X R) (s : Finset (Fin t)) (y x : ↥s → X) :
    power (padded A) t (spread s y) (spread s x) = onSubset A s y x := by
  rw [power_apply, ← prod_subset (subset_univ s)
    (fun i _ hi => by simp [padded,spread,hi]),← prod_attach]
  exact prod_congr rfl (fun i _ => by simp [padded,spread,i.property])

theorem padded_row [Fintype X] (A : Matrix X X R) (s : Finset (Fin t)) (y : ↥s → X)
    (v : Columns t (Option X) → R) :
    (power (padded A) t).mulVec v (spread s y) =
      (onSubset A s).mulVec (v ∘ spread s) y := by
  rw [mulVec,dotProduct,← Equiv.sum_comp (flattenEquiv t X), Fintype.sum_sigma,
    sum_eq_single_of_mem s (mem_univ _)]
  · exact sum_congr rfl (fun x _ => congrArg (· * v (spread s x)) (padded_on A s y x))
  · intro r _ hr
    apply sum_eq_zero
    intro x _
    exact mul_eq_zero_of_left (cross_zero A hr.symm y x) _

end BSV2.Kernel
