import BSV2.PowerVec

/-! A geometric Vandermonde matrix over a commutative ring via a Hankel product and two diagonal factors. -/
namespace BSV2.Coding.Chirp
open Finset
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] {u s k : ℕ}

def tri (n : ℕ) := n*(n+1)/2

theorem two_tri (n : ℕ) : 2*tri n = n*(n+1) := by
  have h : ∃ a, n*(n+1)=2*a := by
    induction n with
    | zero => exact ⟨0,rfl⟩
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      exact ⟨a+n+1,by nlinarith⟩
  obtain ⟨a,ha⟩ := h
  rw [tri,ha,Nat.mul_div_cancel_left _ (by decide)]

theorem tri_add (i j : ℕ) : tri (i+j) = tri i + tri j + i*j := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  rw [Nat.mul_add,Nat.mul_add,two_tri,two_tri,two_tri]
  ring

noncomputable def down (t : E) (i : ℕ) := Ring.inverse t ^ tri i

theorem phase (t : E) (h : IsUnit t) (i j : ℕ) :
    (t^i)^j = down t j * t^tri (i+j) * down t i := by
  have cancel (a : ℕ) : t^a * Ring.inverse t ^ a = 1 := by
    rw [← mul_pow,Ring.mul_inverse_cancel t h,one_pow]
  rw [← pow_mul,tri_add,pow_add,pow_add,down,down]
  calc
    _ = (t^tri i * Ring.inverse t ^ tri i) * (t^tri j * Ring.inverse t ^ tri j) *
          t^(i*j) := by rw [cancel,cancel,one_mul,one_mul]
    _ = _ := by ac_rfl

end BSV2.Coding.Chirp
