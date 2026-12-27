import BSV2.PolyTapeCorrect
import BSV2.LunaRatePolyCost

/-! Connect the physical layer format to the polynomial product on finite vectors. The unused input coordinates may hold arbitrary values. -/
namespace BSV2.Appendix.Product.Tape
open Finset ShortCost
variable {R : Type} [CommRing R] {U W q u l n c A k w i d : ℕ}
  {x y : ℕ → R} {X Y : Grid R}

def Plan.Correct (P : Plan R) (U : ℕ) : Prop :=
  2*U ≤ P.width ∧ ∀ (x y : ℕ → R) (i : Fin (2*U)),
    P.eval x y i.val = linearProduct U (takeAt U x) (takeAt U y) i

omit [CommRing R] in
theorem start (hU : 0<U) (x : ℕ → R) : Holds (width U) 1 U x (fun _ => x) := by
  intro p hp d hd
  rw [show p=0 by omega,Nat.zero_mul,Nat.zero_add]
  exact ⟨hd.trans_le ((by omega : U ≤ 2*U).trans (input_le hU)),rfl⟩

theorem circuit_correct [Nontrivial R] (hl : l=2 ∨ l=3) {z : R} (hz : z*(l:R)=1)
    (U : ℕ) : (circuit l z U).Correct U := by
  by_cases hU : 0<U
  · refine ⟨input_le hU,fun x y i => ?_⟩
    have h := (evaluate hl hU hz (start hU x) (start hU y) 0 (by decide) i.val i.isLt).2
    rw [Nat.zero_mul,Nat.zero_add] at h
    exact h.trans (convolve_eq U (fun _ => x) (fun _ => y) 0 i)
  · exact ⟨by omega,fun _ _ i => (by have := i.isLt; omega)⟩

def feed (U W : ℕ) (i : Fin W) : Option (Fin U) :=
  if h:i.val<U then some ⟨i.val,h⟩ else none

theorem feed_eq (h : 2*U ≤ W) (x : Fin U → R) :
    takeAt U (clip (wires (feed U W) x)) = x := by
  funext i
  have hw : i.val < W := by have := i.isLt; omega
  simp only [takeAt,clip,dite_eq_left hw,wires,feed,dite_eq_left i.isLt,read,Option.elim_some]

private theorem cut_to_product (f : (ℕ → R) → (ℕ → R) → ℕ → R)
    (h : 2*U ≤ W) (g : ∀ (x y : ℕ → R) (i : Fin (2*U)),
      f x y i.val = linearProduct U (takeAt U x) (takeAt U y) i)
    (hp : Bilinear (fun (x y : Fin W → R) (o : Fin W) => f (clip x) (clip y) o.val) k) :
    Bilinear (R:=R) (linearProduct U) k := by
  let put := feed U W
  let get := fun i : Fin (2*U) => some (Fin.castLE h i)
  have hq := hp.sandwich (Feasible.copy put) (Feasible.copy put) (Feasible.copy get)
  simp only [Nat.add_zero] at hq
  refine hq.congr ?_
  intro x y o
  have he := g (clip (wires put x)) (clip (wires put y)) o
  rw [feed_eq h,feed_eq h] at he
  exact he

theorem Plan.Correct.cost {P : Plan R} (h : P.Correct U) :
    Bilinear (R:=R) (linearProduct U) P.cost := by
  apply cut_to_product P.eval h.1 h.2
  have hb := P.bilinear
  unfold Plan.action at hb
  unfold clip
  exact hb

end BSV2.Appendix.Product.Tape
