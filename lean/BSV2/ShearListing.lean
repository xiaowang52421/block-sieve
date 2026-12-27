import BSV2.ShearSource

/-! The public generator reads only the width in register zero. Its variable-length result is the count followed by four words per gate and the ordered output references. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor RAM.Tape RAM.Planes
variable {b : ℕ} [NeZero b] {α : ℝ}

variable {k : ℕ} {P : ShearTable (ZMod b) k} {m : Mem}

structure Listing (P : ShearTable (ZMod b) k) (m : Mem) : Prop where
  count : m 0 = P.count
  gates : ∀ i : Fin P.count, ∀ j < 4, m (4*i.val+j+1) =
    field (digitEquiv b).symm (cubeCode k) (P.gate i) j
  outputs : ∀ o, m (4*P.count+(cubeCode k o).val+1) = Tape.offset (cubeCode k) (P.output o)

theorem Listing.prefix (h : Listing P m) (S i : ℕ) (hi : i < 4*P.count+2^k) :
    m (i+1) = datum (digitEquiv b).symm (cubeCode k) (cubeCode k) P S i := by
  unfold datum
  split
  · have h' := h.gates ⟨i/4,by omega⟩ (i%4) (by omega)
    rw [show 4*(⟨i/4,by omega⟩ : Fin P.count).val+i%4=i by dsimp; omega] at h'
    exact h'
  · rw [dite_eq_left (by omega)]
    have h' := h.outputs ((cubeCode k).symm ⟨i-4*P.count,by omega⟩)
    rw [Equiv.apply_symm_apply] at h'
    simp only [show 4*P.count+(i-4*P.count)=i by omega] at h'
    exact h'

theorem listing_of_prefix (S : ℕ) (hc : m 0=P.count)
    (h : ∀ i<4*P.count+2^k, m (i+1) = datum (digitEquiv b).symm (cubeCode k)
      (cubeCode k) P S i) : Listing P m := by
  refine ⟨hc,?_,?_⟩
  · intro i j hj
    have := i.isLt
    have hp : 0 < (2:ℕ)^k := by positivity
    rw [h _ (by omega),datum,dite_eq_left (by omega)]
    simp only [show (4*i.val+j)/4=i.val by omega,show (4*i.val+j)%4=j by omega,Fin.eta]
  · intro o
    have := (cubeCode k o).isLt
    rw [h _ (by omega),datum,dite_eq_right (by omega),dite_eq_left (by omega)]
    simp only [Nat.add_sub_cancel_left,Fin.eta,Equiv.symm_apply_apply]

structure GeneratedShear (b : ℕ) [NeZero b] (α : ℝ) where
  factor : ℕ
  degree : ℕ
  body : Cmd
  table : ∀ k, ShearTable (ZMod b) k
  good : ∀ k, (table k).Good (shearPower k)
  count : ∀ k, ((table k).count : ℝ) ≤ factor*(2:ℝ)^k*((k:ℝ)+1)^α
  generate : ∀ k, ∃ m, Cmd.Runs 0 (push 0 k) (2^((k+1)*degree)) (2^k*(k+2)^degree) m body ∧
    Listing (table k) m

end BSV2.Appendix.Gen.Emit.Bank
