import BSV2.Network
import Mathlib.Data.Fintype.BigOperators

/-! Reverse an arbitrary wiring, summing repeated output wires rather than overwriting. -/
namespace BSV2
open Finset
variable {R I J O : Type} [CommRing R]

def pairing [Fintype I] (x y : I → R) := ∑ i, x i * y i

theorem pair_bump [Fintype I] [DecidableEq I] (x y : I → R) (u : Option I) (z : R) :
    pairing x (fun i => y i + if u = some i then z else 0) =
      pairing x y + read x u * z := by
  unfold pairing
  simp only [mul_add,sum_add_distrib,mul_ite,mul_zero]
  cases u with
  | none => simp
  | some i => simp

namespace Net

/-- Update destination u by adding a times the source v. An absent destination
represents a discarded zero-input adjoint, and still gets charged a gate. -/
def bump [DecidableEq I] (u : Option I) (v : I) (a : R) : Net R I I :=
  .gate ⟨1,u,a,some v⟩ (.finish (fun i => if u=some i then some none else some (some i)))

theorem run_bump [DecidableEq I] (u : Option I) (v : I) (a : R) (y : I → R) (i : I) :
    (bump u v a).run y i = y i + if u=some i then a*y v else 0 := by
  by_cases h : u=some i
  · subst u
    simp [bump,run,wires,Gate.run]
  · simp [bump,run,wires,h]

omit [CommRing R] in
theorem map_eq_inl {u : Option I} {i : I} :
    u.map (Sum.inl : I → I ⊕ O) = some (.inl i) ↔ u=some i := by cases u <;> simp

omit [CommRing R] in
theorem map_ne_inr (u : Option I) (o : O) : u.map Sum.inl ≠ some (.inr o) := by
  cases u <;> simp

def scatter [DecidableEq I] [DecidableEq O] (s : O → Option I) : List O → Net R O (I ⊕ O)
  | [] => .finish (Sum.elim (fun _ => none) some)
  | o::os => (scatter s os).seq (bump ((s o).map Sum.inl) (.inr o) 1)

theorem scatter_right [DecidableEq I] [DecidableEq O] (s : O → Option I)
    (l : List O) (y : O → R) (o : O) :
    (scatter s l).run y (.inr o) = y o := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    rw [scatter,run_seq,run_bump,ite_eq_right (map_ne_inr _ _),add_zero,ih]

theorem scatter_left [Fintype I] [DecidableEq I] [DecidableEq O] (s : O → Option I)
    (l : List O) (x : I → R) (y : O → R) :
    pairing x (fun i => (scatter s l).run y (.inl i)) =
      (l.map (fun o => read x (s o)*y o)).sum := by
  induction l with
  | nil =>
    simp [pairing,scatter,run,wires]
  | cons o os ih =>
    simp only [scatter,run_seq,run_bump,scatter_right,map_eq_inl,one_mul,List.map_cons,List.sum_cons]
    rw [pair_bump,ih,add_comm]

@[simp] theorem size_scatter [DecidableEq I] [DecidableEq O] (s : O → Option I) (l : List O) :
    (scatter (R:=R) s l).size = l.length := by
  induction l with
  | nil => rfl
  | cons o os ih => rw [scatter,size_seq,ih]; rfl

noncomputable def reverseWires [Fintype O] (s : O → Option I) : Net R O I := by
  classical
  exact (scatter s univ.toList).post Sum.inl

theorem reverseWires_pair [Fintype I] [Fintype O] (s : O → Option I) (x : I → R) (y : O → R) :
    pairing (wires s x) y = pairing x ((reverseWires s).run y) := by
  classical
  rw [reverseWires,run_post]
  exact (show pairing (wires s x) y = (univ.toList.map (fun o => read x (s o)*y o)).sum from
    by rw [← List.sum_toFinset _ univ.nodup_toList, toList_toFinset]; rfl).trans
      (scatter_left s univ.toList x y).symm

@[simp] theorem size_reverseWires [Fintype O] (s : O → Option I) :
    (reverseWires (R:=R) s).size = Fintype.card O := by
  classical
  rw [reverseWires,size_post,size_scatter,length_toList,card_univ]

end Net
end BSV2

