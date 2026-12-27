import BSV2.GenSegment
import Mathlib.Data.List.Flatten

/-! Generic interval identities, before choosing the concrete job. -/
namespace BSV2.RAM.Main.Job.WideJob
open BSV2.RAM.Gen BSV2.Tensor
variable {E : Type} [CommRing E] {G : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem section_chain_empty (s : List (Piece I E)) {a c : ℕ} (h : c≤a) :
    chain (sectionOf a c s) = fun _ => 1 := by
  have he : sectionOf a c s = [] := by
    unfold sectionOf
    apply List.drop_eq_nil_of_le
    simp only [List.length_take]
    omega
  rw [he, chain]

theorem section_chain_single (s : List (Piece I E)) (a : ℕ) (ha : a<s.length) :
    chain (sectionOf a (a+1) s) = factors s[a] := by
  rw [sectionOf, List.drop_take_succ_eq_cons_getElem _ _ ha]
  funext i
  simp [chain]

theorem section_chain_full (s : List (Piece I E)) (d : ℕ) (hd : s.length=d) :
    chain (sectionOf 0 d s) = chain s := by
  rw [sectionOf, ← hd, List.take_length, List.drop_zero]

variable {R : Type} [CommRing R] [Algebra R E] {e : ℕ}

theorem section_expand_empty (W : PowerVec R E e) (s : List (Piece I E))
    {a c : ℕ} (h : c≤a) : W.expandMatrix (product (chain (sectionOf a c s))) = 1 := by
  rw [section_chain_empty s h, product_one, W.expand_one]

end BSV2.RAM.Main.Job.WideJob
