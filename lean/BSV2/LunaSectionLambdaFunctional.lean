import BSV2.LunaSectionLambdaRead
import BSV2.WavePlan

/-! The actual bit at a lane identifies the prepared coefficient. The
linear functional can therefore be evaluated with coefficients read from
the packed table. -/
namespace BSV2.RAM.Gen
open Boundary Planes Finset
variable {p n L S : ℕ} [hp : Fact p.Prime]

theorem stored_bit (h : Seed.Ready p n L S) (d : ℕ) {m : Mem} {a k w i : ℕ}
    (hm : ArrayAt m a (weightSize p d n L S) (weights h d))
    (hk : k<Seed.period n p L S) (hi : i<Seed.rank p L) (z : ZMod (p^(d+1))) :
    (m (a+((k/(lanes (p^(d+1)) (H n))*12005+Layout.code (h.layout.key n w))*
      Seed.rank p L)+i)).testBit
        (z.val*lanes (p^(d+1)) (H n)+k%(lanes (p^(d+1)) (H n))) = true ↔
      (h.design d).data.prepared n k w i = z := by
  let l := lanes (p^(d+1)) (H n)
  have hl : 0<l := lanes_pos ..
  have hg : k/l < groups p d n L S :=
    (Nat.div_lt_iff_lt_mul hl).mpr (hk.trans_le (chunk_cover _ hl))
  have hw := weight_read h hm hg (Layout.code_lt (h.layout.key n w)) hi
  have hr := packed_weight h d (k/l) w i
  rw [← hw] at hr
  have he := hr.2 z (⟨k%l,Nat.mod_lt _ hl⟩ : Fin l)
  change (m (a+((k/l*12005+Layout.code (h.layout.key n w))*Seed.rank p L)+i)).testBit
    (z.val*l+k%l) = true ↔
      (if k/l*l+k%l < Seed.period n p L S then
        (h.design d).data.prepared n (k/l*l+k%l) w i else 0) = z at he
  rw [Nat.div_add_mod',ite_eq_left hk] at he
  exact he

theorem stored_functional (h : Seed.Ready p n L S) (d : ℕ) {m : Mem} {a k : ℕ}
    (hm : ArrayAt m a (weightSize p d n L S) (weights h d))
    (hk : k<Seed.period n p L S) (w : ℕ) (z : Seed.RingAt p d L) :
    (h.design d).data.functional n k w z =
      ∑ i ∈ range (Seed.rank p L), storedCoeff h d m a k w i * (h.design d).data.coord i z := by
  rw [(h.design d).data.prepared_eq (by have := h.resolution.1; omega)
    (Cost.period_cap (h.design d) h.resolution) hk w z]
  apply sum_congr rfl
  intro i hi
  rw [storedCoeff_eq h d hm hk (mem_range.mp hi)]

end BSV2.RAM.Gen

