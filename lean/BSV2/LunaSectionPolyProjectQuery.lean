import BSV2.LunaSectionPolyProject
import BSV2.PolyTapeQuery

/-! The four source taps of a projection row are uniformly queryable. -/
namespace BSV2.Appendix.Product.Tape
open BSV2.Appendix.Gen.Emit
variable {X : Type} {Γ : Gen.Emit.Frame X} {b : ℕ}
  {u i d n c o j : X → ℕ}

theorem rowTap_query (hu : Brief Γ u) (hi : Brief Γ i) (hd : Brief Γ d) (a : ZMod b) :
    Query (b:=b) Γ (fun x => rowTap (u x) (i x) (d x) a) :=
  Query.choose (hd.num.less hu.num)
    (Query.scaled a ((hi.mul hu).add hd)) Query.blank

theorem projectLayer_query (hn : Brief Γ n) (hc : Brief Γ c) (ho : Brief Γ o)
    (hj : Brief Γ j) : Query (b:=b) Γ (fun x => projectLayer (n x) (c x) (o x) (j x)) := by
  have hu := (Brief.const 2).mul hc
  have hi := ho.div hc.num
  have hd := ho.mod hc.num
  have he := hc.add (hd.mod (hn.sub hc.num).num)
  exact Query.choose (hj.num.equal (.const 0)) (rowTap_query hu hi hd 1)
    (Query.choose (hj.num.equal (.const 1)) (rowTap_query hu hi (hn.add hd) 1)
      (Query.choose (hj.num.equal (.const 2)) (rowTap_query hu hi he (-1))
        (Query.choose (hj.num.equal (.const 3)) (rowTap_query hu hi (hn.add he) (-1))
          Query.blank)))

end BSV2.Appendix.Product.Tape