import BSV2.PolyTapeRounds
import BSV2.LunaScalePolyPasses
import BSV2.LunaReachPolyShapeBase
import BSV2.LunaSectionPolyProjectQuery
import BSV2.LunaEdgesPolyEndsQuery
import BSV2.LunaSelectPolyCoeff

/-! Uniform tap queries for the forward and inverse rounds. -/
namespace BSV2.Appendix.Product.Tape

open BSV2.Appendix.Gen.Emit ShortCost

variable {X : Type} {Γ : Gen.Emit.Frame X} {b l : ℕ} {u i o j : X → ℕ}

theorem downRound_query (hl : l=2 ∨ l=3) (hu : Brief Γ u) (hp : ∀ x, 0 < u x)
    (hi : Brief Γ i) (ho : Brief Γ o) (hj : Brief Γ j) :
    Query (b:=b) Γ (fun x => downRound l (u x) (i x) (o x) (j x)) := by
  classical
  have hb := brief_bits hu hp
  have hn := brief_radix hl hu hp
  have hc := brief_degree hl hu hp
  have hw := brief_halfWidth hl hu hp
  have he := brief_radixExp hl hu hp
  have hf := enterLayer_query (b:=b) hu hw hn hc ho hj
  have hs := passes_query hl hn hc he (fun _ => rfl) hi ho hj hf (Query.copy ho hj)
  exact (Query.choose ((Quick.const 32).less hb.num) hs (Query.copy ho hj)).congr
    (fun x => by simp only [downRound]; split <;> rfl)

theorem upRound_query [NeZero b] (z : ZMod b) (hl : l=2 ∨ l=3)
    (hu : Brief Γ u) (hp : ∀ x, 0 < u x)
    (hi : Brief Γ i) (ho : Brief Γ o) (hj : Brief Γ j) :
    Query (b:=b) Γ (fun x => upRound l (u x) z (i x) (o x) (j x)) := by
  classical
  have hb := brief_bits hu hp
  have hn := brief_radix hl hu hp
  have hc := brief_degree hl hu hp
  have hw := brief_halfWidth hl hu hp
  have he := brief_radixExp hl hu hp
  have hz : Brief Γ (fun x => (z ^ radixExp l (u x)).val) := (Coeff.const z).pow he
  have hf := projectLayer_query (b:=b) hn hc ho hj
  have ht := leaveLayer_query hu hw hn hc hz ho hj
  have hs := passes_query hl hn hc he (fun _ => rfl) hi ho hj hf ht
  exact (Query.choose ((Quick.const 32).less hb.num) hs (Query.copy ho hj)).congr
    (fun x => by simp only [upRound]; split <;> rfl)

end BSV2.Appendix.Product.Tape

