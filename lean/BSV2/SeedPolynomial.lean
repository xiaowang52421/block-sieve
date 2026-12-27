import BSV2.SeedLocate
import BSV2.Series

/-! A monotone order extension step. It constructs a polynomial over
the prime field using only quotient-ring calculations. -/
namespace BSV2.Seed
open Polynomial
variable {p J D d q : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K]
  {Q G : (ZMod p)[X]} {v : AdjoinRoot Q}

noncomputable section

def monicOf {R : Type} [CommRing R] (d : ℕ) (a : ℕ → R) :=
  X^d + Poly.polynomial (fun i : Fin d => a i.val)

theorem monicOf_coeff {R : Type} [CommRing R] (d : ℕ) (a : ℕ → R) (j : ℕ) :
    (monicOf d a).coeff j = if j<d then a j else if j=d then 1 else 0 := by
  rw [monicOf,coeff_add,coeff_X_pow,Poly.poly_coeff,coefficient]
  by_cases hj : j<d
  · rw [dite_eq_left hj,ite_eq_left hj,ite_eq_right hj.ne,zero_add]
  · rw [dite_eq_right hj,ite_eq_right hj,add_zero]

theorem monicOf_ok {R : Type} [CommRing R] [Nontrivial R] (d : ℕ) (a : ℕ → R) :
    (monicOf d a).Monic ∧ (monicOf d a).natDegree=d := by
  have hl : (monicOf d a).coeff d=1 := by rw [monicOf_coeff,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
  have he : (monicOf d a).natDegree=d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_)
      (le_natDegree_of_ne_zero (by rw [hl]; exact one_ne_zero))
    intro i hi
    rw [monicOf_coeff,ite_eq_right (not_lt.mpr hi.le),ite_eq_right hi.ne']
  exact ⟨by rw [Monic,leadingCoeff,he,hl],he⟩

def polynomial (v : AdjoinRoot Q) (D : ℕ) :=
  let d := size v D
  monicOf d (collect v d d).2

theorem Live.polynomial_ok (h : Live K J v) (hj : 0<J) (hD : 0<D) (hd : J ∣ p^D-1) :
    Model K J (polynomial v D) ∧ (polynomial v D).natDegree ≤ D := by
  let d := size v D
  let w := collect v d d
  have hs := h.size_ok hj hD hd
  have ha : Agrees K J d w.1 d w.2 := h.collect_ok hj hs.2 d
  obtain ⟨x,hx⟩ := ha.toSplit.nonzero.mp ha.nonempty
  have he := ha.deg x hx
  have hm := minpoly.monic (show IsIntegral (ZMod p) x.val from Algebra.IsIntegral.isIntegral _)
  refine ⟨⟨hj,x.val,ha.primitive x hx,?_⟩,(monicOf_ok _ _).2.le.trans hs.1⟩
  change monicOf d w.2 = _
  ext i
  rw [monicOf_coeff]
  split
  next hi => exact (ha.matches' x hx i hi).symm
  next hi =>
    split
    next heq => rw [heq,← he,hm.coeff_natDegree]
    next hne => exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

def next (G : (ZMod p)[X]) (D J q : ℕ) :=
  polynomial (marker J (expand (ZMod p) q G)) D

theorem Model.next_ok (h : Model K J G) (hq : q.Prime) (hD : 0<D)
    (hc : Fintype.card K = p^D) (hd : J*q ∣ p^D-1) :
    Model K (J*q) (next G D J q) ∧ (next G D J q).natDegree ≤ D :=
  (h.live hq (by rw [hc]; exact hd)).polynomial_ok (Nat.mul_pos h.1 hq.pos) hD hd

end
end BSV2.Seed
