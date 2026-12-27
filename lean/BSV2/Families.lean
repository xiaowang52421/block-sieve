import BSV2.Simultaneous

/-! Existence of an exact family with a proved finite schedule. This statement
is nonuniform. The cost is the scheduled work, not an interpreter's time. -/
namespace BSV2.Cost
open Filter Asymptotics
variable {b t c : ℕ} {a d : ℕ → ℕ}

noncomputable def rateAt (a d : ℕ → ℕ) (n : ℕ) := (1:ℝ)/2+2*((a n:ℝ)/d n)

def Family (b : ℕ) (a d : ℕ → ℕ) :=
  ∀ n : ℕ, Option (Composite b n (balanced n (a n) (d n)))

namespace Family
variable (X : Family b a d)
noncomputable section

def compute (n : ℕ) (F G : ℕ → ZMod b) :=
  match X n with
  | some M => M.run F G
  | none => fun q => direct n F G (n/q)

def charge (t c n : ℕ) :=
  match X n with
  | some M => (M.ledger t c (rateAt a d n)).total
  | none => 64*((quotients n).card+1)^3

def Chosen (t c : ℕ) : Prop :=
  ∀ᶠ n in atTop, 0 < d n ∧ a n ≤ d n ∧
    ∃ A : Composite b n (balanced n (a n) (d n)),
      X n = some A ∧ Sound A t c (rateAt a d n)

theorem correct [NeZero b] (n : ℕ) (f g F G : ℕ → ZMod b)
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g)) :
    OnTable n (X.compute n F G) (pref (dirMul f g)) := by
  unfold compute
  split
  · exact Composite.correct _ hf hg
  · intro q hq
    dsimp only
    rw [direct_eq hf hg (dual_closed hq), mass_reduction _ _ (dual_closed hq),
      dual_involutive hq,pref_dir]

theorem accounted (h : X.Chosen t c) :
    Audited b (exponentCap b t) (prepPower t c) a d (X.charge t c) := by
  filter_upwards [h] with n hn
  obtain ⟨hd,ha,M,hM,hs⟩ := hn
  refine ⟨hd,ha,M.ledger t c (rateAt a d n),hs.fits,?_⟩
  rw [charge,hM]

end
end Family

def Inputs (b t : ℕ) (a d : ℕ → ℕ) :=
  ∀ᶠ n in atTop, 0 < d n ∧ a n ≤ d n ∧ rateAt a d n ≤ 1 ∧ ShearAt b n t (rateAt a d n)

theorem obtain_family (hb : 2 ≤ b) (supply : PrimeSupply) (h : Inputs b t a d) (c : ℕ) :
    ∃ X : Family b a d, X.Chosen t c := by
  classical
  let Good (n : ℕ) := ∃ M : Composite b n (balanced n (a n) (d n)), Sound M t c (rateAt a d n)
  let X : Family b a d := fun n => if h : Good n then some h.choose else none
  refine ⟨X,?_⟩
  filter_upwards [all_resolutions hb supply t c,resolution_eventually,h] with n he hr hn
  obtain ⟨hd,ha,hα,hsh⟩ := hn
  have hi : (1:ℝ)/2 ≤ rateAt a d n := le_add_of_nonneg_right (by positivity)
  have hg : Good n := he _ _ (hr _ _ hd ha) hi hα hsh
  exact ⟨hd,ha,hg.choose,dite_eq_left hg,hg.choose_spec⟩

theorem classical_inputs (b : ℕ) : Inputs b 0 (fun _ => 1) (fun _ => 4) := by
  apply Eventually.of_forall
  intro n
  have he : rateAt (fun _ => 1) (fun _ => 4) n = 1 := by norm_num [rateAt]
  exact ⟨by norm_num,by norm_num,he.le,by rw [he];exact standard _ _⟩

/-- Exact quotient tables, and the 1/4 exponent with a fixed polyloglog loss,
for the same family. The sole additional mathematical premise is PrimeSupply. -/
theorem quarter_schedule (hb : 2 ≤ b) (supply : PrimeSupply) (c : ℕ) :
    ∃ X : Family b (fun _ => 1) (fun _ => 4),
      (∀ n (f g F G : ℕ → ZMod b), OnTable n F (pref f) → OnTable n G (pref g) →
        OnTable n (X.compute n F G) (pref (dirMul f g))) ∧
      X.Chosen 0 c ∧
      (fun n => (X.charge 0 c n:ℝ)) =O[atTop] classical (exponentCap b 0) := by
  obtain ⟨X,hX⟩ := obtain_family hb supply (classical_inputs b) c
  have : NeZero b := ⟨by omega⟩
  exact ⟨X,X.correct,hX,classical_bound (X.accounted hX)⟩

end BSV2.Cost
