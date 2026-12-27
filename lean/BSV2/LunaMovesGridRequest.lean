import BSV2.LunaMovesGridRecords
import BSV2.LunaSpaceGridPlacement

/-! Execute a request using the concrete uniform shear generator. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice (Mode)
noncomputable section

variable {p d : ℕ} {b : Family p d} [hp : Fact p.Prime]
variable {F : Kernel (p^(d+1))} {c h : ℕ} {z : WideJob p d b} {v : Request} {m : Mem}

theorem request_run (op : Mode) (qc : Capacity F c h z)
    (hroom : v.origin ≤ (z.val.n+2)^c) (hlength : v.groups ≤ (z.val.n+2)^c)
    (hpos : 0 < v.width) (hblock : v.band < axes z / v.width)
    (hr : Records c z v m) (D : Lot z v)
    (hd : Groups (code z) m (v.data c z.val.n) D) :
    op.GenericPerforms F.source (Supply.base p) c (F.degree c) (params z v) m
      (10*(charge op F h z v+1)) (fun w =>
        Keeps v.origin ((z.val.n+2)^(2*c+5)) m w ∧
        Groups (code z) w (v.data c z.val.n) (response op z v D)) := by
  let : NeZero (p^(d+1)) := F.nz
  let : Fact (1 < p^(d+1)) := ⟨lt_of_lt_of_le (by decide : 1<2) (two p d)⟩
  let : NeZero z.val.lanes := ⟨(Boundary.lanes_pos ..).ne'⟩
  have cs := cold_space_word F qc hroom hlength
  intro s
  obtain ⟨w,hw,hu,_,hres,hout⟩ :=
    op.genericCold_ok (c:=c) (t:=v.origin) (m₀:=z.val.n)
      (B:=2^RAM.wordBits z.val.n (F.degree c+2)-1)
      (l:=Supply.base p) (L:=z.val.lanes) (G:=axes z) (F:=strideAt z)
      (V:=rankAt z) (n:=clockAt z) (k:=v.groups) (R:=z.val.S)
      (D:=v.width) (j:=v.band) F.source s v.neg v.adj v.rev
      z.positive z.val.rank_pos z.val.size.stride (radix_choice p) (radix_unit d hp.out)
      cs.base cs.cap hpos hblock cs.level cs.pre cs.mem cs.ceil cs.room
      hr (section_eval z v) D hd cs.gap cs.data
  have hb : (F.plan v.origin (points z)).stop ≤ v.board c z.val.n := by
    change v.origin + (1+F.source.bankWords _) ≤ Slice.boardAt z.val.n (2*c) v.origin
    have ht := cs.base
    omega
  have hh : Slice.Bounds (F.plan v.origin (points z))
      (2^RAM.wordBits z.val.n (F.degree c+2)-1) z.val.lanes (Supply.base p)
      (v.board c z.val.n) (axes z) (strideAt z) (points z) (rankAt z)
      (clockAt z) v.groups z.val.S v.width v.band (ell z.val.n) :=
    ⟨z.positive,z.val.rank_pos,z.val.size.stride,radix_choice p,radix_unit d hp.out,
      hb,F.bounds hres.ready qc.cache,hpos,hblock,F.sound _ _,cs.room⟩
  have ht : 6+F.source.prepTime (Nat.log 2 (points z))+
      (siteOverhead v.groups (points z) (rankAt z)+tagTime (clockAt z)+
        op.measured (F.plan v.origin (points z)) ((engine p d b).slice z v.lo v.hi)
          (scores z v) (v.board c z.val.n) (strideAt z) (rankAt z) (clockAt z)
          v.groups v.width v.band (ell z.val.n)) ≤ 10*(charge op F h z v+1) := by
    exact Mode.generic_time (q:=b.D+97) op (scores z v) hh (qc.paid v.origin)
      (F.nonneg z.val.n) qc.ready.floor (by change 5 ≤ ell z.val.P.n; have hh := z.val.size.large; change 16000 ≤ ell z.val.P.n at hh; omega)
      qc.ready.cost qc.ready.startup_div qc.time ((engine p d b).slice z v.lo v.hi)
  have he : Slice.dataAt z.val.n (2*c) v.origin+v.groups*(rankAt z*points z) ≤
      Slice.endAt z.val.n (2*c) v.origin :=
    GenericSpace.data_extent (qc.ready.data.trans qc.size) hlength
  have hk : Keeps v.origin ((z.val.n+2)^(2*c+5)) m w :=
    GenericSpace.retain he hu
  exact ⟨w,hw.mono ht,hk,hout⟩

end
end BSV2.RAM.GridRun.Job.WideJob

