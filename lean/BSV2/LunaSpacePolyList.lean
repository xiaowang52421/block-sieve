import BSV2.LunaSpacePolyListBase

/-! Uniform queries for the words of a generated multiplication plan. -/
namespace BSV2.Appendix.Product.Tape
open BSV2.Appendix.Gen.Emit RAM
noncomputable section
variable {b : ℕ} {P : ℕ → Plan (ZMod b)}

private theorem briefChoose {X : Type} {Γ : Gen.Emit.Frame X} {p : X → Prop}
    [DecidablePred p] {a c : X → ℕ} (ht : Test Γ p) (ha : Brief Γ a) (hc : Brief Γ c) :
    Brief Γ (fun x => if p x then a x else c x) :=
  ⟨ht.choose ha.num hc.num,(ha.short.max hc.short).mono (fun x => by
    split
    · exact le_max_left _ _
    · exact le_max_right _ _)⟩

theorem Produced.datum_brief (h : Produced P) {Y : Type} {Δ : Gen.Emit.Frame Y}
    {f : Y → ℕ} (p : Live origin Δ f) {idx : Y → ℕ} (hi : Brief Δ idx) :
    Brief Δ (fun y => (P (f y)).datum (idx y)) := by
  have hw := h.width p
  have hh := h.depth p
  have hL : Brief Δ (fun y => (P (f y)).layerWords) :=
    (((((Brief.const 3).mul hh).mul hw).mul (.const 6)).mul (.const 2))
  let d := fun y => idx y-2
  have hd : Brief Δ d := hi.sub (.const 2)
  have ht := hd.div (Quick.const 2)
  have hu := ht.div (Quick.const 6)
  have hli := hu.div hw.num
  have hlo := hu.mod hw.num
  have hlj := ht.mod (Quick.const 6)
  have hq := h.layer p hli hlo hlj
  have hcoeff : Brief Δ (fun y => if d y%2=0 then
      ((P (f y)).layer (d y/2/6/(P (f y)).width) (d y/2/6%(P (f y)).width) (d y/2%6)).coeff.val
      else ((P (f y)).layer (d y/2/6/(P (f y)).width) (d y/2/6%(P (f y)).width) (d y/2%6)).src) :=
    briefChoose ((hd.mod (Quick.const 2)).num.equal (.const 0)) hq.coeff hq.src
  let t := fun y => d y - (P (f y)).layerWords
  have htail : Brief Δ t := hd.sub hL.num
  have htp := htail.div (Quick.const 2)
  have hpi := htp.div (Quick.const (2^32))
  have hpj := htp.mod (Quick.const (2^32))
  have hp := h.pairs p hpi hpj
  have hpair : Brief Δ (fun y => if t y%2=0 then
      ((P (f y)).pairs (t y/2/(2^32)) (t y/2%(2^32))).1 else
      ((P (f y)).pairs (t y/2/(2^32)) (t y/2%(2^32))).2) :=
    briefChoose ((htail.mod (Quick.const 2)).num.equal (.const 0)) hp.1 hp.2
  exact briefChoose (hi.num.equal (.const 0)) hw
    (briefChoose (hi.num.equal (.const 1)) hh
      (briefChoose (hd.num.less hL.num) hcoeff hpair))

theorem Produced.computable (h : Produced P) :
    ComputableList (fun u => (P u).length) (fun u i => (P u).datum i) := by
  have hw := h.width (Live.refl origin)
  have hh := h.depth (Live.refl origin)
  have hl : Brief origin (fun u => (P u).length) :=
    ((Brief.const 2).add (((((Brief.const 3).mul hh).mul hw).mul (.const 6)).mul (.const 2))).add
      ((hw.mul (.const (2^32))).mul (.const 2))
  refine ⟨hl,?_⟩
  intro Y Δ f p i hi _
  exact (h.datum_brief p hi).num

end
end BSV2.Appendix.Product.Tape
