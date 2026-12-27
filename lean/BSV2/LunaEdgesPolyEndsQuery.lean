import BSV2.LunaEdgesPolyEndsLeave
import BSV2.PolyTapeQuery

/-! Query the two endpoint layers from short descriptions of their indices. -/
namespace BSV2.Appendix.Product.Tape
open BSV2.Appendix.Gen.Emit
variable {D : Type} {Γ : Gen.Emit.Frame D} {b : ℕ}
  {u w n c o j p i d : D → ℕ} {z : D → ZMod b}

theorem enterLayer_query (hu : Brief Γ u) (hw : Brief Γ w) (hn : Brief Γ n)
    (hc : Brief Γ c) (ho : Brief Γ o) (hj : Brief Γ j) :
    Query (b:=b) Γ (fun x => enterLayer (u x) (w x) (n x) (c x) (o x) (j x)) := by
  have hp := ho.div hc.num
  have hd := ho.mod hc.num
  have he := hd.add (hw.mul (hp.mod hn.num))
  have ha := ((hp.div hn.num).mul hu).add he
  exact Query.choose ((hj.num.equal (.const 0)).and
      ((hd.num.less hw.num).and (he.num.less hu.num)))
    (Query.wire ha) Query.blank

theorem leaveTap_query (hn : Brief Γ n) (hc : Brief Γ c) (hz : Brief Γ (fun x => (z x).val))
    (hp : Brief Γ p) (hi : Brief Γ i) (hd : Brief Γ d) :
    Query (b:=b) Γ (fun x => leaveTap (n x) (c x) (z x) (p x) (i x) (d x)) := by
  have ha := (((hp.mul hn).add ((hn.sub hi.num).mod hn.num)).mul hc).add hd
  exact Query.choose ((hi.num.less hn.num).and (hd.num.less hc.num))
    (Query.tap hz ha) Query.blank

theorem leaveLayer_query (hu : Brief Γ u) (hw : Brief Γ w) (hn : Brief Γ n)
    (hc : Brief Γ c) (hz : Brief Γ (fun x => (z x).val))
    (ho : Brief Γ o) (hj : Brief Γ j) :
    Query (b:=b) Γ (fun x => leaveLayer (u x) (w x) (n x) (c x) (z x) (o x) (j x)) := by
  have h2 := (Brief.const 2).mul hu
  have hp := ho.div h2.num
  have hd := ho.mod h2.num
  have hi := hd.div hw.num
  have hr := hd.mod hw.num
  have ht := leaveTap_query hn hc hz hp hi hr
  have ht' := Query.choose ((Quick.const 0).less hi.num)
    (leaveTap_query hn hc hz hp (hi.sub (.const 1)) (hr.add hw)) Query.blank
  exact Query.choose (hj.num.equal (.const 0)) ht
    (Query.choose (hj.num.equal (.const 1)) ht' Query.blank)

end BSV2.Appendix.Product.Tape
