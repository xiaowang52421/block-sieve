import BSV2.GenTickCut

/-! Half-open intervals of a sequential transform in execution order. -/
namespace BSV2.RAM.Gen
open Sync Tensor

def sectionOf {X : Type} (a c : ℕ) (s : List X) := (s.take c).drop a

theorem section_snoc {X : Type} (a c : ℕ) (s : List X) (y : X) :
    sectionOf a c (s++[y]) =
      if a≤s.length ∧ s.length<c then sectionOf a c s++[y] else sectionOf a c s := by
  unfold sectionOf
  by_cases h : c≤s.length
  · rw [List.take_append_of_le_length h,ite_eq_right (by omega)]
  have g : (s++[y]).length≤c := by simp; omega
  rw [List.take_of_length_le g,List.take_of_length_le (by omega : s.length≤c)]
  by_cases u : a≤s.length
  · rw [List.drop_append_of_le_length u,ite_eq_left (by omega)]
  rw [ite_eq_right (by omega),List.drop_eq_nil_of_le (by simp;omega :
      (s++[y]).length≤a),List.drop_eq_nil_of_le (by omega : s.length≤a)]

variable {G : ℕ} {T : Type} [CommRing T] {J : Fin G → Type}
  [∀ i,Fintype (J i)] [∀ i,DecidableEq (J i)]

theorem section_action (a c : ℕ) (s : List (Piece J T)) (y : Piece J T) (i : Fin G) :
    (chain (sectionOf a c (s++[y])) i).mulVec =
      (if a≤s.length ∧ s.length<c then (chain [y] i).mulVec else id) ∘
        (chain (sectionOf a c s) i).mulVec := by
  rw [section_snoc]
  split
  · funext x
    rw [chain_append,← Matrix.mulVec_mulVec]
    rfl
  rfl

end BSV2.RAM.Gen
