import BSV2.RAMHankelRun
import BSV2.ChirpProduct

/-! Two address plans specialized to the geometric Vandermonde matrix. The inverse direction is its base-coordinate transpose. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine Coding.Chirp
variable {b L M u k s : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E] (B : PowerVec (ZMod b) E u) (t : E)

abbrev Labels (u : ℕ) := Fin (u*(u*u))

def label (v : Labels u) : Tag u := (v.divNat,v.modNat.divNat,v.modNat.modNat)

noncomputable def headCoeff (v : Labels u) := Coding.Chirp.left B t (label v).2.1
def bodyCoeff (v : Labels u) := middle B t (label v).2.2
noncomputable def endCoeff (v : Labels u) := Coding.Chirp.right B t (label v)

noncomputable def forward (h : k≤s) : Plan b where
  inputs := k
  outputs := s*u
  tags := u*(u*u)
  terms := u*u
  span := s
  count := k
  valid := h
  atInput := fun _ j => j
  atOutput := fun j a => digit j.modNat a
  shift := fun j => j.divNat
  pre := headCoeff B t
  core := bodyCoeff B t
  post := endCoeff B t

noncomputable def backward (h : k≤s) : Plan b where
  inputs := s*u
  outputs := k
  tags := u*(u*u)
  terms := u*(u*u)
  span := s
  count := s
  valid := le_rfl
  atInput := fun r j => digit j r.divNat
  atOutput := fun _ a => a
  shift := fun j => j.castLE h
  pre := endCoeff B t
  core := bodyCoeff B t
  post := headCoeff B t

theorem sum_digit {m n : ℕ} {A : Type} [AddCommMonoid A] (f : Fin (m*n) → A) :
    ∑ i, f i = ∑ x : Fin m, ∑ y : Fin n, f (digit x y) := by
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    congrArg f (Fin.ext (by change y.val+n*x.val=x.val*n+y.val; ac_rfl))

end BSV2.RAM.Hankel
