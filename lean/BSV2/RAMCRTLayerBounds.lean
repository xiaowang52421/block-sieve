import BSV2.RAMLongProfile

/-! Reduction of the two asymptotic statements to a single-layer RAM
construction at each prime power, with a common profile for all levels. -/
namespace BSV2.RAM.Main
open Job
open Recovery (block context)
open Appendix.Gen.Emit
open Cost Filter
variable {b n S : ℕ}

open Asymptotics

def LocalProgram (p d b : ℕ) [Fact p.Prime] (a : ℕ → ℕ) :=
  ∃ (N k : ℕ) (T : ℕ → ℕ → ℕ), Profiled p d a k T ∧
    Layers p d b a N T false 11 ∧ Layers p d b a N T false 12 ∧ Layers p d b a N T true 11

def Layered (a : ℕ → ℕ) (i : Part b) :=
  @LocalProgram i.val i.exponent b ⟨i.prime⟩ a

theorem Layered.staged {a : ℕ → ℕ} {i : Part b} (h : Layered a i)
    (ha : ∀ᶠ n in atTop, 0<a n) : Staged a i := by
  let : Fact i.val.Prime := ⟨i.prime⟩
  obtain ⟨N,k,T,hT,h₁,h₂,h₃⟩ := h
  exact LongProgram.stages (p:=i.val) (d:=i.exponent) (b:=b) (a:=a)
    ⟨N,k+9,_,hT.bound ha,h₁,h₂,h₃⟩

theorem quarter_of_layers [NeZero b] (hb : 2≤b)
    (h : ∀ i : Part b, Layered (fun _ => 4) i) :
    ∃ (c k : ℕ) (T : ℕ → ℕ) (q : Cmd), CorrectWithin b c T q ∧
      (fun n => (T n:ℝ)) =O[atTop] (fun n => Cost.target (1/4) n*(ell n:ℝ)^k) :=
  quarter_of_stages hb (fun i => (h i).staged (Eventually.of_forall fun _ => by decide))

theorem adaptive_of_layers [NeZero b] (hb : 2≤b) {A : Appendix.Gen.Machines b}
    (D : Appendix.Gen.Suite A) (h : ∀ i : Part b, Layered (den D.registry.spent) i) :
    ∃ (c : ℕ) (T : ℕ → ℕ) (q : Cmd), CorrectWithin b c T q ∧
      ∀ ε : ℝ, 0 < ε → (fun n => (T n:ℝ)) =o[atTop] goalRate ε :=
  adaptive_of_stages hb D (fun i => (h i).staged ((adaptive_den D).mono fun _ z => z.1))

end BSV2.RAM.Main
