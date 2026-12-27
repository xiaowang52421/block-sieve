import BSV2.LunaSpaceGridTourSetup

/-! Changing the sign leaves the physical request and its space certificate intact. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Appendix.Gen.Emit
noncomputable section
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {q : X → Request} {s loc src dst : X → ℕ}
variable {z : WideJob p d b} {v : Request} {β a : ℕ} {F : Kernel (p^(d+1))} {c h : ℕ}

theorem TourSpace.sign (P : TourSpace F c h z v β a) (neg : Bool) :
    TourSpace F c h z {v with neg:=neg} β a := by
  refine ⟨P.start,P.pos,P.bound,P.cap,?_⟩
  intro i hi
  have r := P.room i hi
  exact ⟨r.start,r.space,r.cap,r.tick,r.groups,r.limit⟩

theorem Express.sign (E : Express Γ q) (neg : Bool) :
    Express Γ (fun y => {q y with neg:=neg}) :=
  ⟨E.origin,E.lo,E.hi,E.ref,E.groups,E.width,E.band,.const neg.toNat,E.adj,E.rev⟩

def Tour.sign (T : Tour Γ u q s loc src dst F c h) (neg : Bool) :
    Tour Γ u (fun y => {q y with neg:=neg}) s loc src dst F c h :=
  ⟨T.live,T.req.sign neg,T.beta,T.address,T.input,T.output,T.source,T.target,
    fun y => (T.space y).sign neg⟩

end
end BSV2.RAM.GridRun.Job.WideJob
