import BSV2.GridRunInput
import BSV2.SparseCountLocator
import BSV2.Growth

/-! Uniform numerical bounds for the padded tensor input. Local tables, the
support, and the actual padding of the program are supplied separately. -/
namespace BSV2.RAM.GridRun.Input
open Cost Filter
noncomputable section
variable {p d : ℕ}

/-- Integer envelopes for the parameters of the tensor input. The bounds on
the local alphabet are stated with L+2, so L=0 and L=1 are allowed. -/
structure PaperBounds (A L : ℕ) (x : Input p d) : Prop where
  volume : x.N ≤ 2^(A * H x.n)
  groups : x.r ≤ 2^(ell x.n ^ A)
  many : 2^(ell x.n ^ 8) ≤ x.r
  pad : ∃ j, x.G = 2^j
  axes : x.G ≤ 2*H x.n
  arity : ∀ i, Fintype.card (x.I i) ≤ x.F
  stride : x.F ≤ x.N
  budget : (x.U+1)*(L+1) ≤ 2^(A * ell x.n ^ 2)
  alphabet : x.F ≤ (L+2)^A
  program : x.ticks ≤ ell x.n ^ A
  nonempty : 0 < x.ticks
  height : x.h ≤ H x.n
  support : x.support.card*2^x.h ≤ x.N

/-- Bounds used after singleton-axis padding, including the empty-axis case. -/
theorem padded_axes {g n : ℕ} (hg : g ≤ H n) :
    (∃ j, SparseCount.padded g = 2^j) ∧ SparseCount.padded g ≤ 2*H n :=
  ⟨⟨_, rfl⟩, SparseCount.padded_le (H_pos n) hg⟩

theorem padded_ticks (n t A : ℕ) (ht : t ≤ ell n ^ A) :
    0 < max t 1 ∧ max t 1 ≤ ell n ^ A :=
  ⟨lt_of_lt_of_le (by decide : 0 < 1) (le_max_right ..),
    max_le ht (Nat.pow_pos (ell_pos n))⟩

private theorem height_room {n : ℕ} (hn : 0 < n) : 2^(H n) ≤ n+2 := by
  have h := H_pos n
  rw [show 2^(H n) = 2*2^(H n-1) by
    rw [← pow_succ', Nat.sub_add_cancel h]]
  have h' := sqrt_lower hn
  nlinarith [Nat.sqrt_le n]

/-- All nonlocal thresholds follow uniformly from a single exponent A.
The large-n threshold depends only on A, not on the individual input. -/
theorem paper_size (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : Input p d) (L : ℕ), x.n = n →
      PaperBounds A L x → x.Size (A+1) (A+1) := by
  filter_upwards [Cost.ell_to_top.eventually (eventually_ge_atTop (max 16000 (A*(A+1)))),
    Cost.ell_to_top.eventually (eventually_ge_atTop 2),
    Cost.ell_absorb_nat 1 3, Cost.ell_absorb_nat 1 A,
    eventually_ge_atTop (1:ℕ)] with n hA he h3 hpow hn
  simp only [one_mul] at h3 hpow
  intro x L hx s
  subst n
  have hh := height_room (show 0 < x.n by omega)
  have hp : 0 < ell x.n := ell_pos _
  have hAA : A*(A+1) ≤ ell x.n := (le_max_right ..).trans hA
  have hAn : A ≤ ell x.n := by nlinarith
  have hL : L+1 ≤ 2^(A*ell x.n^2) := by
    calc
      L+1 = 1*(L+1) := by simp
      _ ≤ (x.U+1)*(L+1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := s.budget
  have hU : x.U ≤ 2^(A*ell x.n^2) := by
    calc
      x.U ≤ x.U+1 := by omega
      _ = (x.U+1)*1 := by simp
      _ ≤ (x.U+1)*(L+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := s.budget
  have hL' : L+2 ≤ 2^((A+1)*ell x.n^2) := by
    calc
      L+2 ≤ 2*(L+1) := by omega
      _ ≤ 2*2^(A*ell x.n^2) := Nat.mul_le_mul_left _ hL
      _ = 2^(A*ell x.n^2+1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        have : 1 ≤ ell x.n ^ 2 := Nat.pow_pos hp
        nlinarith)
  have hsmall : x.F ≤ 2^(ell x.n^3) := by
    calc
      x.F ≤ (L+2)^A := s.alphabet
      _ ≤ (2^((A+1)*ell x.n^2))^A := Nat.pow_le_pow_left hL' _
      _ = 2^(((A+1)*ell x.n^2)*A) := by simp only [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        calc
          ((A+1)*ell x.n^2)*A = (A*(A+1))*ell x.n^2 := by ring
          _ ≤ ell x.n * ell x.n^2 := Nat.mul_le_mul_right _ hAA
          _ = ell x.n^3 := by ring)
  refine ⟨?_, ?_, ?_, ?_, s.many, s.pad, s.axes, s.arity, s.stride, ?_, ?_, ?_,
    s.nonempty, s.height, s.support⟩
  · exact (le_max_left ..).trans hA
  · exact (Nat.pow_le_pow_right (by decide : 0<2) h3).trans hh
  · calc
      x.N ≤ 2^(A*H x.n) := s.volume
      _ = (2^(H x.n))^A := by rw [Nat.mul_comm A, pow_mul]
      _ ≤ (x.n+2)^A := Nat.pow_le_pow_left hh _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  · calc
      x.r ≤ 2^(ell x.n ^ A) := s.groups
      _ ≤ 2^(H x.n) := Nat.pow_le_pow_right (by decide) hpow
      _ ≤ x.n+2 := hh
      _ ≤ (x.n+2)^(A+1) := Nat.le_self_pow (by omega) _
  · exact hsmall
  · exact hU.trans (Nat.pow_le_pow_right (by decide) (by
      calc
        A*ell x.n^2 ≤ ell x.n * ell x.n^2 := Nat.mul_le_mul_right _ hAn
        _ = ell x.n^3 := by ring
        _ ≤ 7*ell x.n^3 := by omega))
  · calc
      2*x.ticks ≤ 2*(ell x.n^A) := Nat.mul_le_mul_left _ s.program
      _ ≤ (ell x.n^A)*ell x.n := by
        simpa only [Nat.mul_comm 2] using Nat.mul_le_mul_left (ell x.n^A) he
      _ = _ := (pow_succ ..).symm

end
end BSV2.RAM.GridRun.Input