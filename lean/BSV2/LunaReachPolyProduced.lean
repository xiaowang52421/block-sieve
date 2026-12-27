import BSV2.LunaReachPolyProducedShape
import BSV2.LunaSpacePolyListBase
import BSV2.LunaMovesPolySchoolQuery
import BSV2.LunaSelectPolyRounds

/-! Uniform queries for all three portions of the complete plan. -/
namespace BSV2.Appendix.Product.Tape
open BSV2.Appendix.Gen.Emit ShortCost
variable {X : Type} {Γ : Gen.Emit.Frame X} {U i o j : X → ℕ} {b l : ℕ}

theorem front_query (hl : l=2 ∨ l=3) (h : Brief Γ U) (hi : Brief Γ i)
    (ho : Brief Γ o) (hj : Brief Γ j) :
    Query (b:=b) Γ (fun x => front l (U x) (i x) (o x) (j x)) := by
  have hs := brief_segment h
  have hu := brief_lengthAt hl h (hi.div hs.num)
  exact downRound_query hl hu (fun x => lengthAt_pos hl _ _)
    (hi.mod hs.num) ho hj

theorem back_query [NeZero b] (z : ZMod b) (hl : l=2 ∨ l=3) (h : Brief Γ U)
    (hi : Brief Γ i) (ho : Brief Γ o) (hj : Brief Γ j) :
    Query (b:=b) Γ (fun x => backLayer l (U x) z (i x) (o x) (j x)) := by
  have hs := brief_segment h
  have ht := (((brief_bits_all h).sub (Quick.const 1)).sub (hi.div hs.num).num)
  have hu := brief_lengthAt hl h ht
  exact upRound_query z hl hu (fun x => lengthAt_pos hl _ _)
    (hi.mod hs.num) ho hj

theorem circuit_layer_query [NeZero b] (z : ZMod b) (hl : l=2 ∨ l=3)
    (h : Brief Γ U) (hi : Brief Γ i) (ho : Brief Γ o) (hj : Brief Γ j) :
    Query (b:=b) Γ (fun x => (circuit l z (U x)).layer (i x) (o x) (j x)) := by
  classical
  have hd := brief_depth h
  have hfront := front_query (b:=b) hl h (hi.mod hd.num) ho hj
  have hback := back_query z hl h (hi.sub ((Brief.const 2).mul hd).num) ho hj
  exact (Query.choose (hi.num.less (((Brief.const 2).mul hd).num)) hfront hback).congr
        (fun x => by
      change (if i x < 2 * depth (U x) then
        front l (U x) (i x % depth (U x)) (o x) (j x)
        else backLayer l (U x) z (i x - 2 * depth (U x)) (o x) (j x)) =
        (if i x < 2 * depth (U x) then front l (U x) (i x % depth (U x))
         else backLayer l (U x) z (i x - 2 * depth (U x))) (o x) (j x)
      by_cases hx : i x < 2 * depth (U x) <;> simp [hx])

theorem circuit_produced {b l : ℕ} [NeZero b] (hl : l=2 ∨ l=3) (z : ZMod b) :
    Produced (circuit l z) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro Y Δ f p
    exact brief_width (live_brief p)
  · intro Y Δ f p
    exact brief_depth (live_brief p)
  · intro Y Δ f p i o j hi ho hj
    exact circuit_layer_query z hl (live_brief p) hi ho hj
  · intro Y Δ f p o j ho hj
    have hu := live_brief p
    exact schoolPairs_query (brief_width hu)
      (brief_lengthAt hl hu (brief_bits_all hu)) ho hj

end BSV2.Appendix.Product.Tape





