import BSV2.FixedRings

/-! Diagonal selection with one fixed accounting exponent. The stage
thresholds introduced here are mathematical bounds. Effectively computing
them is a separate uniformity question. -/
namespace BSV2.Cost
open Filter Asymptotics Kernel
variable {b t c j : ℕ} {α ε : ℝ}

def Available (b v : ℕ) (α : ℝ) :=
  ∀ q : Part b, Kernels (ZMod (Part.modulus q)) v 1 α

theorem across_parts (b : ℕ) (hα : 0 ≤ α) (h : FourierBound α) :
    ∀ᶠ v in atTop, Available b v α := by
  unfold Available
  apply eventually_all.mpr
  intro q
  obtain ⟨C,hC⟩ := available (all_primes (Part.prime q) hα h (Part.exponent q))
  exact eventually_atTop.mpr ⟨C,hC⟩

noncomputable def stageRate (j : ℕ) : ℝ := (1:ℝ)/2 + 2*(1/(2*(j:ℝ)))

theorem stage_eq (a : ℕ → ℕ) (n : ℕ) :
    rateAt (fun _ => 1) (fun i => 2*a i) n = stageRate (a n) := by
  simp [rateAt,stageRate]

theorem stage_range (hj : 3 ≤ j) : (1:ℝ)/2 < stageRate j ∧ stageRate j ≤ 1 := by
  have h : (3:ℝ) ≤ j := by exact_mod_cast hj
  unfold stageRate
  constructor
  · apply lt_add_of_pos_right; positivity
  · have ht := one_div_le_one_div_of_le (show (0:ℝ) < 6 by norm_num)
      (show (6:ℝ) ≤ 2*j by linarith)
    linarith

def StageBounds (b : ℕ) (spent : ℕ → ℕ) : Prop :=
  ∀ j, 3 ≤ j → ∀ v, spent j ≤ v → Available b v (stageRate j)

def AllRadices : Prop := ∀ α : ℝ, (1:ℝ)/2 < α → α ≤ 1 → FourierBound α

theorem thresholds (b : ℕ) (h : AllRadices) : ∃ spent, StageBounds b spent := by
  have hl (j : ℕ) : ∃ s : ℕ, 3 ≤ j → ∀ v, s ≤ v → Available b v (stageRate j) := by
    by_cases hj : 3 ≤ j
    · obtain ⟨ha,hb⟩ := stage_range hj
      obtain ⟨s,hs⟩ := eventually_atTop.mp (across_parts b (by linarith) (h _ ha hb))
      exact ⟨s,fun _ => hs⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose g hg using hl
  exact ⟨g,hg⟩

theorem stage_inputs {spent : ℕ → ℕ} (hs : StageBounds b spent) :
    Inputs b 1 (fun _ => 1) (den spent) := by
  filter_upwards [completed spent] with n hn
  obtain ⟨hj,_,hv⟩ := hn
  have he : rateAt (fun _ => 1) (den spent) n = stageRate (stage spent n) :=
    stage_eq (stage spent) n
  rw [he]
  refine ⟨?_,?_,(stage_range hj).2,hs _ hj _ hv⟩ <;> unfold den <;> omega

theorem constant_inputs {spent : ℕ → ℕ} (hs : StageBounds b spent) (hj : 3 ≤ j) :
    Inputs b 1 (fun _ => 1) (fun _ => 2*j) := by
  filter_upwards [ell_to_top.eventually (eventually_ge_atTop (spent j))] with n hv
  have he : rateAt (fun _ => 1) (fun _ => 2*j) n = stageRate j := stage_eq (fun _ => j) n
  rw [he]
  exact ⟨by omega,by omega,(stage_range hj).2,hs _ hj _ hv⟩

theorem fixed_schedule (hb : 2 ≤ b) (supply : PrimeSupply) (h : AllRadices)
    (he : 0 < ε) (c : ℕ) :
    ∃ (j : ℕ) (X : Family b (fun _ => 1) (fun _ => 2*j)),
      (∀ n (f g F G : ℕ → ZMod b), OnTable n F (pref f) → OnTable n G (pref g) →
        OnTable n (X.compute n F G) (pref (dirMul f g))) ∧
      X.Chosen 1 c ∧ (fun n => (X.charge 1 c n:ℝ)) =O[atTop] goalRate ε := by
  obtain ⟨spent,hs⟩ := thresholds b h
  obtain ⟨j,hj,hj'⟩ := choose_stage he
  obtain ⟨X,hX⟩ := obtain_family hb supply (constant_inputs hs hj) c
  have : NeZero b := ⟨by omega⟩
  refine ⟨j,X,X.correct,hX,(epsilon_bound (X.accounted hX) hj' ?_).trans (rate_compare he.le)⟩
  exact Eventually.of_forall fun _ => by simp

theorem single_schedule (hb : 2 ≤ b) (supply : PrimeSupply) (h : AllRadices) (c : ℕ) :
    ∃ (spent : ℕ → ℕ) (X : Family b (fun _ => 1) (den spent)),
      StageBounds b spent ∧
      (∀ n (f g F G : ℕ → ZMod b), OnTable n F (pref f) → OnTable n G (pref g) →
        OnTable n (X.compute n F G) (pref (dirMul f g))) ∧
      X.Chosen 1 c ∧ ∀ ε : ℝ, 0 < ε →
        (fun n => (X.charge 1 c n:ℝ)) =o[atTop] goalRate ε := by
  obtain ⟨spent,hs⟩ := thresholds b h
  obtain ⟨X,hX⟩ := obtain_family hb supply (stage_inputs hs) c
  have : NeZero b := ⟨by omega⟩
  exact ⟨spent,X,hs,X.correct,hX,fun _ he => uniform_strict (X.accounted hX) he⟩

end BSV2.Cost
