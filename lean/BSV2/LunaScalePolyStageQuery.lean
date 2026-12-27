import BSV2.LunaScalePolyStage
import BSV2.PolyTapeQuery

namespace BSV2.Appendix.Product.Tape

open BSV2.Appendix.Gen.Emit
variable {X : Type} {Γ : Gen.Emit.Frame X} {n c A o j : X → ℕ} {b : ℕ}

private theorem brief_choice {P : X → Prop} [DecidablePred P]
    {a d : X → ℕ} (ht : Test Γ P) (ha : Brief Γ a) (hd : Brief Γ d) :
    Brief Γ (fun x => if P x then a x else d x) :=
  ⟨ht.choose ha.num hd.num, (ha.short.max hd.short).mono
    (fun x => by split <;> [exact le_max_left ..; exact le_max_right ..])⟩

private theorem brief_back {v : X → ℕ} (hn : Brief Γ n) (ha : Brief Γ A)
    (hv : Brief Γ v) :
    Brief Γ (fun x => back (n x) (A x) (v x)) :=
  ((hv.add (hn.sub ((ha.mod hn.num).num))).mod hn.num)

private theorem brief_angle {p t : X → ℕ} (hn : Brief Γ n) (ha : Brief Γ A)
    (hp : Brief Γ p) (ht : Brief Γ t) :
    Brief Γ (fun x => angle (n x) (A x) (p x) (t x)) :=
  ha.mul ((((hp.mod hn.num).div ha.num).mul ht))

private theorem brief_prior {p t : X → ℕ} (hn : Brief Γ n) (ha : Brief Γ A)
    (hp : Brief Γ p) (ht : Brief Γ t) (l : ℕ) :
    Brief Γ (fun x => prior (n x) (A x) l (p x) (t x)) := by
  have hAl := ha.mul (Brief.const l)
  have hf := (hp.mod hn.num).div ha.num
  have hr := (hp.mod hn.num).mod ha.num
  exact (((hp.div hn.num).mul hn).add ((hf.mod ((hn.div hAl.num).num)).mul hAl)).add
    (hr.add (ha.mul ht))

/-- A uniform per-tap query for the flattened butterfly. -/
theorem butterfly_query (hn : Brief Γ n) (hc : Brief Γ c) (l : ℕ)
    (ha : Brief Γ A) (ho : Brief Γ o) (hj : Brief Γ j) :
    Query (b:=b) Γ (fun x => butterfly (n x) (c x) l (A x) (o x) (j x)) := by
  classical
  have hp := ho.div hc.num
  have hd := ho.mod hc.num
  have ht := hj.div (Quick.const 2)
  have heven := (hj.mod (Quick.const 2)).num.equal (Quick.const 0)
  have he := brief_choice heven hd (hc.add (hd.mod ((hn.sub hc.num).num)))
  have hv := brief_back hn (brief_angle hn ha hp ht) he
  have hs := ((brief_prior hn ha hp ht l).mul hc).add hv
  have hcoeff : Brief Γ (fun x => (if j x%2=0 then (1 : ZMod b) else -1).val) :=
    (brief_choice heven (Brief.const (1 : ZMod b).val) (Brief.const (-1 : ZMod b).val)).congr
      (fun x => by split <;> simp_all)
  have htap : Query (b:=b) Γ (fun x =>
      Tap.mk (if j x%2=0 then 1 else -1)
        (prior (n x) (A x) l (o x/c x) (j x/2)*c x +
          back (n x) (angle (n x) (A x) (o x/c x) (j x/2))
            (if j x%2=0 then o x%c x else c x+o x%c x%(n x-c x)))) :=
    Query.tap hcoeff hs
  exact (Query.choose (((hj.div (Quick.const 2)).num.less (Quick.const l)).and
      (hv.num.less hc.num)) htap Query.blank).congr (fun x => rfl)

end BSV2.Appendix.Product.Tape
