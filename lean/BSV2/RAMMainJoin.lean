import BSV2.RAMMainRoute

/-! Prepare the inverse from the untouched raw relation in the live
memory, then traverse the groups and restore the output to row order. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}


noncomputable section

variable {A B : ∀ x, (f x).Band}

theorem adapt (t : Live (frame p d b) Γ f)
    (hs : ∀ x, (f x).PairBands (A x) (B x) (Γ.mem x)) :
    Work Γ (fun x => inverseTime (f x).U) (fun x w =>
      Region (f x).n 10 (f x).m w ∧ (f x).Records (A x) (B x) w) := by
  let q := p^(d+1)
  have args := Ports.cons (shape.rank t) (.cons (polyAddr t) (.cons (invAddr t) .nil))
  have peak := (t.wide (block_wide (by decide : 11≤14))).max (.const (q*q+2*q))
  apply Work.call (inverseSeries q) args peak
  intro x
  let z := f x
  have e : z.basis.relation.natDegree=z.U := by
    rw [z.relation]
    exact z.design.rank.symm
  obtain ⟨_,hk⟩ := (hs x).stable
  have u := z.raw.transfer hk (Or.inl
    (z.poly_end.trans (Recovery.block_mono _ (by decide : 9≤11))))
  obtain ⟨w,hv,hw,hh⟩ := prepare (Γ.regs x) (le_max_right _ _) u z.plan_order
    (z.inverse_end.trans (le_max_left _ _)) e
  have hl : Region z.n 10 z.m w :=
    ((hs x).stable.lower (by decide)).trans (Region.of_keeps hw le_rfl)
  refine ⟨w,hv,hl,?_,hh,(hs x).first.right hw z.inverse_end,(hs x).second.right hw
    (z.inverse_end.trans (Recovery.block_mono _ (by decide : 11≤12)))⟩
  obtain ⟨_,hr⟩ := hl
  exact z.coeffs.left hr le_rfl

def localTime (x : Job p d b) := inverseTime x.U+(x.freqTime+x.turnOut)

theorem combine (t : Live (frame p d b) Γ f)
    (hs : ∀ x, (f x).PairBands (A x) (B x) (Γ.mem x)) :
    Work Γ (fun x => (f x).localTime) (fun x w =>
      Region (f x).n 10 (f x).m w ∧ RowMem.Stored w (block (f x).n 11)
        ((f x).asRows ((f x).product (A x) (B x)))) := by
  apply Work.seq (S:=fun x => (f x).freqTime+(f x).turnOut) (adapt t hs)
  intro Y Δ g l hl
  apply Work.seq (S:=fun y => (f (g y)).turnOut)
    (frequencies (t.trans l) (fun y => (hl y).2))
  intro Z Θ k s h
  have r := (t.trans l).trans s
  apply ((config.scope r).backward
    (F:=fun z => (f (g (k z))).product (A (g (k z))) (B (g (k z))))
    ((gapAt 14).scope r) ((gapAt 11).scope r) ((gapAt 15).scope r) (fun z => (h z).2)
    (fun z => (f (g (k z))).packed_room (by decide : 14<15))
    (fun z => (f (g (k z))).row_room (by decide : 11<15))).post
  intro z w hw
  have h₁ := Region.block_write (h z).1 (by decide : 10≤13)
  have h₂ := Region.switch hw.1 (Recovery.block_mono _ (by decide : 10≤15))
    (Recovery.block_mono _ (by decide : 10≤11))
  exact ⟨((hl _).1.trans h₁).trans h₂,hw.2⟩

end

end BSV2.RAM.Main.Job
