import BSV2.GenWeightTable
import BSV2.LunaSectionLambdaBits

/-! Decode the functional coefficients from the actual packed weight table. -/
namespace BSV2.RAM.Gen
open Boundary Planes
variable {p n L S : ℕ} [hp : Fact p.Prime]

noncomputable def storedCoeff (h : Seed.Ready p n L S) (d : ℕ)
    (m : Mem) (a k w i : ℕ) : ZMod (p^(d+1)) :=
  let l := lanes (p^(d+1)) (H n)
  let addr := a+((k/l*12005+Layout.code (h.layout.key n w))*Seed.rank p L)+i
  bitCoeff (p^(d+1)) l m addr (k%l)

theorem storedCoeff_eq (h : Seed.Ready p n L S) (d : ℕ) {m : Mem} {a k w i : ℕ}
    (hm : ArrayAt m a (weightSize p d n L S) (weights h d))
    (hk : k<Seed.period n p L S) (hi : i<Seed.rank p L) :
    storedCoeff h d m a k w i = (h.design d).data.prepared n k w i := by
  let b := p^(d+1)
  let l := lanes b (H n)
  let : NeZero b := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hl : 0<l := lanes_pos ..
  have hg : k/l < groups p d n L S :=
    (Nat.div_lt_iff_lt_mul hl).mpr (hk.trans_le (chunk_cover _ hl))
  have hw := weight_read h hm hg (Layout.code_lt (h.layout.key n w)) hi
  have hr : Rep (fun u : Fin l =>
      let t := k/l*l+u.val
      if t<Seed.period n p L S then (h.design d).data.prepared n t w i else 0)
      (m (a+((k/l*12005+Layout.code (h.layout.key n w))*Seed.rank p L)+i)) := by
    rw [hw]
    exact packed_weight h d (k/l) w i
  have he := bitCoeff_rep hr (⟨k%l,Nat.mod_lt _ hl⟩ : Fin l)
  change bitCoeff b l m
    (a+((k/l*12005+Layout.code (h.layout.key n w))*Seed.rank p L)+i) (k%l) = _
  rw [he]
  change (if k/l*l+k%l < Seed.period n p L S then
    (h.design d).data.prepared n (k/l*l+k%l) w i else 0) = _
  rw [Nat.div_add_mod',ite_eq_left hk]

end BSV2.RAM.Gen


