import BSV2.Branch

/-! The concrete transpose of a batched normal-input circuit. -/
namespace BSV2.Row
open SparseCount Coding
variable {R : Type} [CommRing R] {G e r : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem luna_batch_atInput_forward (A : Op I e R) (S : Finset (Address I))
    (Q : Net R (Fin r × Cell I e) (Fin r × Cell I e))
    (hQ : Q.run = batch r (atInput A S))
    (x : Fin r × Cell I e → R) (hx : ∀ g i, i.1 ∉ S → x (g,i) = 0)
    (g : Fin r) (i : Cell I e) :
    Q.run x (g,i) = A.mulVec (fun j => x (g,j)) i := by
  rw [hQ]
  change A.mulVec (pick (strip e S) (fun j => x (g,j))) i = _
  have he : pick (strip e S) (fun j => x (g,j)) = fun j => x (g,j) := by
    funext j
    by_cases hj : j.1 ∈ S
    · simp only [pick, strip_mem, hj, ↓reduceIte]
    · simp only [pick, strip_mem, hj, ↓reduceIte, hx g j hj]
  rw [he]

theorem luna_batch_atInput_transpose (A : Op I e R) (S : Finset (Address I))
    (Q : Net R (Fin r × Cell I e) (Fin r × Cell I e))
    (hQ : Q.run = batch r (atInput A S)) (x : Fin r × Cell I e → R)
    (g : Fin r) (i : Cell I e) :
    Q.transpose.run x (g,i) =
      if i.1 ∈ S then A.transpose.mulVec (fun j => x (g,j)) i else 0 := by
  have he : Q.transpose.run x =
      batch r (fun y => pick (strip e S) (A.transpose.mulVec y)) x := by
    apply pairing_ext
    intro y
    rw [← Net.transpose_pair, hQ]
    apply batch_pair
    intro u v
    change pairing (A.mulVec (pick (strip e S) u)) v =
      pairing u (pick (strip e S) (A.transpose.mulVec v))
    calc
      _ = pairing (pick (strip e S) u) (A.transpose.mulVec v) := by
        simpa only [Matrix.transpose_transpose] using
          (transpose_pair A.transpose (pick (strip e S) u) v)
      _ = _ := pick_pair _ _ _
  rw [he]
  change pick (strip e S) (A.transpose.mulVec (fun j => x (g,j))) i = _
  simp only [pick, strip_mem]

end BSV2.Row

