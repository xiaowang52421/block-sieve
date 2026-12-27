import BSV2.RAMMainBucketSize

/-! One polynomial word ceiling suffices for every group, including
all temporary words of both packed polynomial multiplications. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}


noncomputable section

def ceiling (x : Job p d b) :=
  let q := p^(d+1)
  q+2^(q*x.lanes)+(q*q+2*q)+2^32+(144*(8*x.cells)+144)+
    (block x.n 15+623*x.cells^2)

theorem ceiling_wide : Wide (frame p d b) ceiling := by
  let q := p^(d+1)
  have c : Wide (frame p d b) cells := cell_cap.num.wide
  have t := (((Bound.const q).add (bitSpace (p:=p) (d:=d) (b:=b) q)).add
    (.const (q*q+2*q))).add (.const (2^32))
  have u := ((Bound.const 144).mul ((Bound.const 8).mul c)).add (.const 144)
  exact (t.add u).add ((gapAt 15).num.wide.add ((Bound.const 623).mul (c.raised 2)))

theorem ceiling_fit (x : Job p d b) :
    Fit (p^(d+1)) x.lanes x.ceiling (Supply.base p) (8*x.cells) := by
  have hc := x.cells_pos
  refine ⟨⟨?_,?_⟩,?_,by omega,radix_choice p,radix_unit d hp.out,?_,?_⟩ <;>
    unfold ceiling <;> try unfold ModFits
  all_goals
    dsimp only
    have := Nat.zero_le (2^(p^(d+1)*x.lanes))
    omega

theorem kernel_fit (x : Job p d b) (r : x.Index) :
    Freq.KernelFit (p^(d+1)) x.lanes x.ceiling (Supply.base p) x.Q x.U
      x.inverseAt x.polynomialAt (x.offset 11 r) (x.offset 12 r)
      (block x.n 13) (x.offset 14 r) := by
  have h := x.offset_start 14 r
  refine Freq.limits x.ceiling_fit ?_ ?_ ?_ ?_ ?_ ?_
  · exact x.inverse_end.trans ((Recovery.block_mono _ (by decide : 11≤14)).trans h)
  · exact x.poly_end.trans ((Recovery.block_mono _ (by decide : 9≤14)).trans h)
  · exact (x.offset_end 11 r).trans ((x.packed_room (by decide : 11<14)).trans h)
  · exact (x.offset_end 12 r).trans ((x.packed_room (by decide : 12<14)).trans h)
  · exact (x.panel_eq ▸ x.panel_room : block x.n 13+4*x.cells ≤ block x.n 14).trans h
  · have hu := (x.offset_end 14 r).trans (x.packed_room (by decide : 14<15))
    exact (Nat.add_le_add_right ((Nat.le_add_right ..).trans hu) _).trans (Nat.le_add_left ..)

end

end BSV2.RAM.Main.Job
