import BSV2.RAMCRTFactor

/-! Projection of the actual main term, including the reduction of both
mass vectors read by the machine. Reconstruction uses a finite sum. -/
namespace BSV2.RAM.Main
open Job
open Recovery (block context)
open Appendix.Gen.Emit
open Cost Filter
variable {b n S : ℕ}

namespace CRT
open Finset

def value (i : Part b) (L : Labels n S) (F G : ℕ → ZMod b) :=
  fastMain L (RowMem.reduce i.modulus (mass n F)) (RowMem.reduce i.modulus (mass n G))

def partialSum (s : Finset (Part b)) (L : Labels n S) (F G : ℕ → ZMod b) (j : ℕ) :=
  ∑ i ∈ s, inject i (value i L F G j)

theorem value_eq [NeZero b] (i : Part b) (L : Labels n S) (F G : ℕ → ZMod b) (j : ℕ) :
    value i L F G j = i.project (Recovery.middle L F G j) := by
  rw [value,Recovery.middle,fastMain_eq,fastMain_eq]
  simp only [mainPart,map_sum,apply_ite (⇑i.project),map_mul,map_zero,project_val,RowMem.reduce]

theorem sum_eq [NeZero b] (L : Labels n S) (F G : ℕ → ZMod b) :
    partialSum univ L F G = Recovery.middle L F G := by
  funext j
  simp only [partialSum,value_eq]
  exact recover _

theorem sum_insert (i : Part b) {s : Finset (Part b)} (hi : i ∉ s)
    (L : Labels n S) (F G : ℕ → ZMod b) (j : ℕ) :
    partialSum (insert i s) L F G j =
      inject i (value i L F G j)+partialSum s L F G j :=
  Finset.sum_insert hi

end CRT

def Component (a : ℕ → ℕ) (i : Part b) (k : ℕ) (T : ℕ → ℕ) (c : Cmd) :=
  ∀ᶠ n in atTop, Smooth n (parameter n) → Resolution n (resolution a n) →
    ∀ B, (n+2)^(50+k) ≤ B → ∀ z : Recovery.Space n b (resolution a n) B,
      ∀ (F G : ℕ → ZMod b) (m s : Mem), Recovery.Finished m z.labels F G →
        ∃ w, Cmd.Runs m (context s a n) B (T n) w c ∧ Region n 8 m w ∧
          Prefix.Input w n (block n 10) (CRT.value i z.labels F G)

def HasComponent (a : ℕ → ℕ) (i : Part b) :=
  ∃ (k j : ℕ) (T : ℕ → ℕ) (c : Cmd), Budgeted a j T ∧ Component a i k T c

end BSV2.RAM.Main
