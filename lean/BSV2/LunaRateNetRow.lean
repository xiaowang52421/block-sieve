import BSV2.Network

namespace BSV2.Net

open Finset
variable {R : Type} [CommRing R]

/-- Accumulate the first `n` weighted wires, starting at `a`. -/
def dotRow : (n : ℕ) → {I : Type} → (ℕ → R) → (ℕ → Option I) → Option I → Net R I Unit
  | 0, _, _, _, a => .finish (fun _ => a)
  | n+1, _, c, s, a => .gate ⟨c 0, s 0, 1, a⟩
      (dotRow n (fun j => c (j+1)) (fun j => (s (j+1)).map some) (some none))

@[simp] theorem size_dotRow {I : Type} (n : ℕ) (c : ℕ → R) (s : ℕ → Option I) (a : Option I) :
    (dotRow n c s a).size = n := by
  induction n generalizing I c s a with
  | zero => rfl
  | succ n ih => simp only [dotRow, size, ih]

theorem run_dotRow {I : Type} (n : ℕ) (c : ℕ → R) (s : ℕ → Option I) (a : Option I)
    (x : I → R) :
    (dotRow n c s a).run x () = read x a + ∑ j ∈ range n, c j * read x (s j) := by
  induction n generalizing I c s a x with
  | zero => simp only [dotRow, run, wires, sum_range_zero, add_zero]
  | succ n ih =>
    change (dotRow n (fun j => c (j+1)) (fun j => (s (j+1)).map some) (some none)).run
      ((⟨c 0,s 0,1,a⟩ : Gate R I).next x) () = _
    rw [ih]
    have he (j : ℕ) : read ((⟨c 0,s 0,1,a⟩ : Gate R I).next x)
        ((s (j+1)).map some) = read x (s (j+1)) := by
      cases s (j+1) <;> rfl
    simp only [read_some, he, sum_range_succ', Gate.next_gate, Gate.run,
      one_mul]
    ring

end BSV2.Net


