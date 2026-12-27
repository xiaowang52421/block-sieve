import BSV2.UnitStepTransfer

/-! One convolution body for externally supplied resolution and rational balancing, with a maximum over all real input states for each argument list. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords
variable {P : List Instr} {bits K b n R a c t : ℕ} {xs : List ℕ}

open Cost Filter AtResolution Lower
variable {α : ℝ} {q : Cmd} {d k : ℕ}

def Profile (b : ℕ) (α : ℝ) (k : ℕ) (q : Cmd) :=
  ∃ K R C : ℕ, SolvesAtResolution b K R (compile q) ∧
    ∀ᶠ n : ℕ in atTop, ∀ S, PaperRange n S →
      (time b K R (compile q) n [n,S]:ℝ) ≤ (C:ℝ)*((n.sqrt:ℝ) +
        ((S:ℝ)*(H n:ℝ)^(α-1/2)+(n:ℝ)/S)*(ell n:ℝ)^k)

def Selection (b a d k : ℕ) (q : Cmd) :=
  let P := compile (Rational.program a d q)
  ∃ K R C : ℕ, Solves b K R P ∧ ∀ᶠ n : ℕ in atTop,
    (worstTime b K R P n:ℝ) ≤ (C:ℝ)*(n.sqrt:ℝ)*(H n:ℝ)^((a:ℝ)/d)*(ell n:ℝ)^k

def Tradeoff (b : ℕ) (α : ℝ) :=
  ∃ (q : Cmd) (k : ℕ), Profile b α k q ∧
    ∀ a d : ℕ, 0 < d → 4*a ≤ d → α = 1/2+2*((a:ℝ)/d) → Selection b a d k q

theorem profile (h : MeasuredProfile b α k q) : Profile b α k q := by
  obtain ⟨K,R,C,hp,ha,ht⟩ := h
  have h1 : PaperRange 1 1 := by
    simp [PaperRange,show H 1 = 1 by decide,show Nat.sqrt 1 = 1 by decide]
  have hw := ha 1 1 h1
  have hh n S (hs : PaperRange n S) := solve_at (width_of_one hw n) (ha n S hs)
  refine ⟨K,R,C,⟨fixed_of_size hp hw,fun n S hs => (hh n S hs).1⟩,?_⟩
  filter_upwards [ht] with n hn
  intro S hs
  rw [(hh n S hs).2]
  exact hn S hs

theorem selection (h : MeasuredSelection b a d k q) : Selection b a d k q := by
  obtain ⟨K,R,C,hp,ht⟩ := h
  obtain ⟨hs,he⟩ := solved hp
  refine ⟨K,R,C,hs,?_⟩
  rw [he]
  exact ht

theorem tradeoff (h : Linked b α) (hb : 2 ≤ b) : Tradeoff b α := by
  obtain ⟨q,k,hp,hs⟩ := h.measured hb
  exact ⟨q,k,profile hp,fun a d hd ha he => selection (hs a d hd ha he)⟩

theorem Tradeoff.rational {u : ℚ} (h : Tradeoff b (u:ℝ))
    (hl : (1:ℝ)/2 ≤ (u:ℝ)) (hh : (u:ℝ) ≤ 1) :
    ∃ (q : Cmd) (k a d : ℕ), Profile b (u:ℝ) k q ∧ 0 < d ∧
      4*a ≤ d ∧ ((u:ℝ)-1/2)/2 = (a:ℝ)/d ∧ Selection b a d k q := by
  obtain ⟨q,k,hp,hs⟩ := h
  obtain ⟨a,d,hd,ha,he⟩ := rational_exponent u hl hh
  exact ⟨q,k,a,d,hp,hd,ha,he,hs a d hd ha (by linarith)⟩

end BSV2.RAM.Machine.UnitStep
