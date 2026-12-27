import BSV2.RAMPlanes

/-! Read one residue from its one-hot bit planes. -/
namespace BSV2.RAM.Planes
open Finset

def bitCoeff (b L : ℕ) (m : Mem) (a u : ℕ) : ZMod b :=
  ∑ z : Fin b, if (m a).testBit (z.val*L+u) then (z.val : ZMod b) else 0

theorem bitCoeff_rep {b L : ℕ} [NeZero b] {m : Mem} {a : ℕ} {v : V b L}
    (h : Rep v (m a)) (u : Fin L) : bitCoeff b L m a u.val = v u := by
  have he (z : Fin b) : (m a).testBit (z.val*L+u.val) = true ↔
      (z.val : ZMod b) = v u := by
    have hz := h.2 (z.val : ZMod b) u
    rw [ZMod.val_natCast_of_lt z.isLt] at hz
    exact hz.trans eq_comm
  let z : Fin b := ⟨(v u).val,ZMod.val_lt _⟩
  have hz : (z.val : ZMod b) = v u := ZMod.natCast_zmod_val _
  unfold bitCoeff
  rw [sum_eq_single_of_mem z (mem_univ _) (fun x _ hx => ?_)]
  · rw [ite_eq_left ((he z).mpr hz),hz]
  · rw [ite_eq_right]
    intro hb
    apply hx
    apply Fin.ext
    have hh := congrArg ZMod.val ((he x).mp hb)
    simpa only [ZMod.val_natCast_of_lt x.isLt] using hh

end BSV2.RAM.Planes

