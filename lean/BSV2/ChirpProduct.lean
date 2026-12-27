import BSV2.ChirpPhase

/-! Only three basis indices are needed to reduce geometric coding to base ring products. -/
namespace BSV2.Coding.Chirp
open Finset
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] {u s k : ℕ}

variable (B : PowerVec R E u)

theorem expand_left (x y : E) (c : Fin u) :
    B.encode (x*y) c =
      ∑ a : Fin u, B.encode x a * B.encode (B.T^a.val*y) c := by
  conv_lhs => lhs; lhs; rw [← B.decode_encode x]
  simp only [PowerVec.decode,sum_mul,B.encode_sum,mul_assoc,B.encode_scale]

theorem triple (x y z : E) (c : Fin u) :
    B.encode (x*y*z) c =
      ∑ a : Fin u, ∑ b : Fin u,
        B.encode x a * B.encode y b * B.encode (B.T^a.val*B.T^b.val*z) c := by
  rw [mul_assoc,expand_left]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_left_comm,expand_left B y,mul_sum]
  exact sum_congr rfl fun b _ => by rw [← mul_assoc,← mul_assoc,mul_comm (B.T^b.val)]

abbrev Tag (u : ℕ) := Fin u × Fin u × Fin u

noncomputable def left (t : E) (a : Fin u) (j : ℕ) := B.encode (down t j) a
def middle (t : E) (b : Fin u) (n : ℕ) := B.encode (t^tri n) b
noncomputable def right (t : E) (w : Tag u) (i : ℕ) :=
  B.encode (B.T^w.2.1.val*B.T^w.2.2.val*down t i) w.1

theorem matrix (t : E) (h : IsUnit t) (c : Fin u) (i j : ℕ) :
    B.encode ((t^i)^j) c =
      ∑ a : Fin u, ∑ b : Fin u, left B t a j * middle B t b (i+j) * right B t (c,a,b) i := by
  rw [phase t h,triple]
  rfl

end BSV2.Coding.Chirp
