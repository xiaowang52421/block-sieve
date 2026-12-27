import BSV2.RAMShortJob

/-! The suffix after the three transform buffers is reused by the
children. Every child is a strictly shallower piece of syntax. -/
namespace BSV2.RAM.Short
open DFT
variable {J : Job} {D z P B : ℕ}

theorem Job.pitches (J : Job) : J.w ≤ J.l₁ ∧ J.p ≤ J.l₂ ∧
    J.w ≤ J.p ∧ J.p ≤ J.r ∧ J.r ≤ J.last := by
  have := J.buffer
  unfold Job.l₁ Job.l₂ at *
  omega

theorem Job.slab_le (J : Job) : J.slab ≤ (J.h+2)*(2*J.K) := by
  have hh : J.j+1 ≤ J.h+2 := by unfold j q; omega
  calc
    _ = (J.j+1)*(2*J.K) := by unfold slab fftSpan T; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hh

theorem Job.row_le (hz : z < J.N) (hl : J.K = 2^J.k) :
    z*J.L + J.L ≤ J.T ∧ z*(2*J.L)+2*J.L ≤ 2*J.T := by
  rw [J.doubled hl,← Nat.succ_mul,← Nat.succ_mul,show 2*(J.N*J.L)=J.N*(2*J.L) by ring]
  exact ⟨Nat.mul_le_mul_right _ hz,Nat.mul_le_mul_right _ hz⟩

namespace Valid

theorem small (h : Valid J D P B) : J.L ≤ J.K := by
  rw [J.split h.length]
  exact Nat.le_mul_of_pos_left _ (by unfold Job.Q; positivity)

theorem suffix (h : Valid J (D+1) P B) : J.last+space D J.h J.L ≤ P := by
  have h₁ : space D J.h J.L ≤ space D J.h J.K := Nat.mul_le_mul_left _ h.small
  have h₂ := Nat.mul_le_mul_left 4 J.slab_le
  have he : space (D+1) J.h J.K = space D J.h J.K + 4*((J.h+2)*(2*J.K)) := by
    unfold space; ring
  have hw := h.work
  rw [he] at hw
  rw [J.buffer.2.2.1]
  omega

theorem reaches (h : Valid J (D+1) P B) : J.last ≤ B :=
  (Nat.le_add_right _ _).trans (h.suffix.trans h.bound)

theorem child (h : Valid J (D+1) P B) (hz : z < J.N) :
    Valid (J.child z) D P B := by
  obtain ⟨hi,hj⟩ := Job.row_le hz h.length
  obtain ⟨ha,hb,_,he⟩ := J.buffer
  have hc := J.pitches
  refine ⟨h.toFit,h.bits,rfl,?_,?_,?_,?_,h.suffix,h.bound⟩
  · change J.e ≤ D*J.h
    have hh := h.depth
    rw [Nat.succ_mul] at hh
    unfold Job.e Job.q
    omega
  · change J.l₁+z*J.L+J.L ≤ J.r+z*(2*J.L)
    omega
  · change J.l₂+z*J.L+J.L ≤ J.r+z*(2*J.L)
    omega
  · change J.r+z*(2*J.L)+2*J.L ≤ J.last
    omega

end Valid
end BSV2.RAM.Short
