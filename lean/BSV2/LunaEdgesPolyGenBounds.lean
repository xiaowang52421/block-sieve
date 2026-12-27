import BSV2.Monic
import BSV2.ShortCostProgram

/-! Fixed monic division inherits the bilinear multiplication bound after
    padding the dividend to a fixed multiple of the divisor degree. -/
namespace BSV2.Poly.Fixed
open Polynomial
variable {R : Type} [CommRing R]

def pad (u v : ℕ) (i : Fin v) : Option (Fin u) :=
  if h : i.val < u then some ⟨i.val,h⟩ else none

theorem polynomial_pad {u v : ℕ} (hu : u ≤ v) (x : Fin u → R) :
    Poly.polynomial (wires (pad u v) x) = Poly.polynomial x := by
  ext i
  rw [Poly.poly_coeff,Poly.poly_coeff]
  by_cases hi : i < u
  · have hv : i < v := hi.trans_le hu
    simp [coefficient,hi,hv,wires,read,pad]
  · by_cases hv : i < v
    · simp [coefficient,hi,hv,wires,read,pad]
    · simp [coefficient,hi,hv]

def budget (u : ℕ) := 2^32*16000*u*(ShortCost.bits u)^32

theorem monic_multiple [Nontrivial R] {F : Polynomial R} {u d c l : ℕ}
    (hl : l=2 ∨ l=3) (hlR : IsUnit (l:R)) (hm : F.Monic)
    (hd : F.natDegree=d) (hd0 : 0<d) (hc : 1<c) (hu : u ≤ c*d) :
    (∀ x : Fin u → R, Poly.polynomial (wires (pad u (c*d)) x) = Poly.polynomial x) ∧
    Feasible (fun x : Fin u → R => Poly.quotient F (wires (pad u (c*d)) x)) (budget (c*d)) ∧
    Feasible (fun x : Fin u → R => Poly.remainder F (wires (pad u (c*d)) x))
      (2*budget (c*d)+c*d) := by
  have hv : F.natDegree < c*d := by
    rw [hd]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hc hd0
  have hp : 0 < F.natDegree := hd.symm ▸ hd0
  have hg := Short.short_quasi (R:=R) hl hlR (c*d)
  have hq : Feasible (Poly.quotient (u:=c*d) F) (budget (c*d)) :=
    Poly.quotient_cost hm hp hv hg
  have hr : Feasible (Poly.remainder (u:=c*d) F) (2*budget (c*d)+c*d) :=
    Poly.remainder_cost hm hp hv hg
  exact ⟨polynomial_pad hu,hq.pre (pad u (c*d)),hr.pre (pad u (c*d))⟩

end BSV2.Poly.Fixed


