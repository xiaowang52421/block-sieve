import BSV2.Transpose
import BSV2.LunaScaleVDenseAction

namespace BSV2.RAM.Gen.ListedGrid

open Finset
variable {R X : Type} [CommRing R] [DecidableEq X] {m : ℕ}

/-- Enumerate an index type in the order supplied by its code. -/
def ordinalList (c : X ≃ Fin m) : List X := (List.finRange m).map c.symm

omit [DecidableEq X] in
@[simp] theorem length_ordinalList (c : X ≃ Fin m) : (ordinalList c).length = m := by
  simp only [ordinalList, List.length_map, List.length_finRange]

omit [DecidableEq X] in
theorem nodup_ordinalList (c : X ≃ Fin m) : (ordinalList c).Nodup :=
  (List.nodup_finRange _).map c.symm.injective

@[simp] theorem toFinset_ordinalList [Fintype X] (c : X ≃ Fin m) :
    (ordinalList c).toFinset = univ := by
  apply Finset.eq_univ_of_forall
  intro x
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨c x, List.mem_finRange _, c.symm_apply_apply x⟩)

/-- Transpose a network by reversing its gates, using the given enumeration. -/
def reverseBy (c : X ≃ Fin m) (P : Net R X X) : Net R X X := P.adj (ordinalList c)

@[simp] theorem size_reverseBy (c : X ≃ Fin m) (P : Net R X X) :
    (reverseBy c P).size = 2*P.size + m := by
  rw [reverseBy, Net.adj_size, length_ordinalList]

omit [DecidableEq X] in
private theorem pairing_matrix [Fintype X] (M : Matrix X X R) (x y : X → R) :
    pairing (M.mulVec x) y = pairing x (M.transpose.mulVec y) := by
  change (∑ i, (∑ j, M i j * x j) * y i) = ∑ j, x j * (∑ i, M i j * y i)
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem run_reverseBy [Fintype X] (c : X ≃ Fin m) (P : Net R X X) (M : Matrix X X R)
    (h : P.run = M.mulVec) : (reverseBy c P).run = M.transpose.mulVec := by
  funext y
  apply pairing_ext
  intro x
  calc
    _ = pairing (P.run x) y :=
      (P.adj_pair (ordinalList c) (toFinset_ordinalList c) (nodup_ordinalList c) x y).symm
    _ = pairing (M.mulVec x) y := by rw [h]
    _ = _ := pairing_matrix M x y

/-- Reverse only when the requested direction is transposed. -/
def orientBy (rev : Bool) (c : X ≃ Fin m) (P : Net R X X) : Net R X X :=
  if rev then reverseBy c P else P

theorem run_orientBy [Fintype X] (rev : Bool) (c : X ≃ Fin m) (P : Net R X X)
    (M : Matrix X X R) (h : P.run = M.mulVec) :
    (orientBy rev c P).run = (Tensor.VDense.orient rev M).mulVec := by
  cases rev
  · exact h
  · exact run_reverseBy c P M h

theorem size_orientBy (rev : Bool) (c : X ≃ Fin m) (P : Net R X X) :
    (orientBy rev c P).size ≤ 2*P.size + m := by
  cases rev
  · change P.size ≤ _
    omega
  · exact (size_reverseBy c P).le

end BSV2.RAM.Gen.ListedGrid

