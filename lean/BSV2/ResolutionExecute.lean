import BSV2.ResolutionLaunch
import BSV2.LunaSelectInputSSum
import BSV2.LunaEdgesInputSProgram
import BSV2.ResolutionAssemble
import BSV2.RAMGeneratedKernels

/-! One command receives both parameters. The same command works for every admissible resolution, and the bound is simultaneous in that resolution. -/
namespace BSV2.RAM.AtResolution
open Cost Filter
variable {α : ℝ} {b k d : ℕ} {T : ℕ → ℕ → ℕ}

open Main

theorem main_of_stages [NeZero b] (h : ∀ i : Part b, Staged α i) :
    ∃ (d j : ℕ) (T : ℕ → ℕ → ℕ) (c : Cmd), Budget α j T ∧ Implements b d T c :=
  InputCRT.complete fun i => (h i).component

theorem executes_of_stages (hb : 2 ≤ b) (h : ∀ i : Part b, Staged α i) :
    ∃ (c k : ℕ) (T : ℕ → ℕ → ℕ) (q : Cmd), Solves b c T q ∧ Budget α k T := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨d,j,R,p,hr,hp⟩ := main_of_stages h
  obtain ⟨c,U,q,hq,hU⟩ := program_of_main hb hp hr
  exact ⟨c,max 9 j,U,q,hq,hU⟩

theorem executes_of_shears (hb : 2 ≤ b) (hu : UniformKernels b α) (ha : 1/2 ≤ α) :
    ∃ (c k : ℕ) (T : ℕ → ℕ → ℕ) (q : Cmd), Solves b c T q ∧ Budget α k T :=
  executes_of_stages hb (fun i => staged i hu ha)

theorem executes_strict (hb : 2 ≤ b) (ha : 1/2 < α) :
    ∃ (c k : ℕ) (T : ℕ → ℕ → ℕ) (q : Cmd), Solves b c T q ∧ Budget α k T :=
  executes_of_stages hb (fun i => staged_strict i ha)

theorem paper_of_stages (hb : 2 ≤ b) (h : ∀ i : Part b, Staged α i) : PaperBound b α := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨d,k,T,q,hT,hq⟩ := main_of_stages h
  exact paper_of_main hb hq hT

theorem paper_of_shears (hb : 2 ≤ b) (hu : UniformKernels b α) (ha : 1/2 ≤ α) :
    PaperBound b α :=
  paper_of_stages hb (fun i => staged i hu ha)

theorem paper_strict (hb : 2 ≤ b) (ha : 1/2 < α) : PaperBound b α :=
  paper_of_stages hb (fun i => staged_strict i ha)

theorem paper_of_listings (hb : 2 ≤ b) (hu : GeneratedKernels b α)
    (hl : 1/2 ≤ α) (hh : α ≤ 1) : PaperBound b α :=
  paper_of_shears hb (hu.uniform hh) hl

end BSV2.RAM.AtResolution
