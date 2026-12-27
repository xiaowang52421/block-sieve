import BSV2.LunaRateNetRow
import BSV2.LunaMovesNetStack

namespace BSV2.Net

open Finset
variable {R : Type} [CommRing R]

/-- A rectangular table of weighted references. Each row uses exactly `n`
binary gates, starting with the zero wire. -/
def dotRows (W n : ℕ) (c : Fin W → ℕ → R) (src : Fin W → ℕ → Option (Fin W)) :
    Net R (Fin W) (Fin W) :=
  (collectFin (fun o => dotRow n (c o) (src o) none)).post (fun o => ⟨o, ()⟩)

theorem run_dotRows (W n : ℕ) (c : Fin W → ℕ → R) (src : Fin W → ℕ → Option (Fin W))
    (x : Fin W → R) (o : Fin W) :
    (dotRows W n c src).run x o = ∑ j ∈ range n, c o j * read x (src o j) := by
  unfold dotRows
  rw [run_post, Function.comp_apply, run_collectFin, run_dotRow]
  simp only [read_zero, zero_add]

@[simp] theorem size_dotRows (W n : ℕ) (c : Fin W → ℕ → R)
    (src : Fin W → ℕ → Option (Fin W)) : (dotRows W n c src).size = W*n := by
  simp only [dotRows, size_post, size_collectFin, size_dotRow, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]

end BSV2.Net
