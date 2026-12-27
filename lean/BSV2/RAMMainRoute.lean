import BSV2.RAMMainRegion

/-! Convert both row arrays into striped frequency arrays in place.
Block 13 and beyond can be reused by each of the two conversions. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}


noncomputable section

abbrev Rows (x : Job p d b) := Switch.Data (p^(d+1)) x.n x.P
def readBand (x : Job p d b) (A : x.Rows) : x.Band :=
  A ∘ site (P:=x.P) (lanes_pos ..)
def asRows (x : Job p d b) (A : x.Band) : x.Rows :=
  deposit (site (P:=x.P) (lanes_pos ..)) A

def turnIn (x : Job p d b) := Switch.toBands (p^(d+1)) x.n x.P
def turnOut (x : Job p d b) := Switch.toRows (p^(d+1)) x.n x.P

theorem row_room (x : Job p d b) {j k : ℕ} (h : j<k) :
    block x.n j+x.span ≤ block x.n k :=
  (Nat.add_le_add_left x.fits _).trans (Recovery.block_room _ h)

structure PairRows (x : Job p d b) (A B : x.Rows) (w : Mem) : Prop where
  stable : Region x.n 11 x.m w
  first : RowMem.Stored w (block x.n 11) A
  second : RowMem.Stored w (block x.n 12) B

structure PairBands (x : Job p d b) (A B : x.Band) (w : Mem) : Prop where
  stable : Region x.n 11 x.m w
  first : Switch.Striped (P:=x.P) (n:=x.n) w (block x.n 11) A
  second : Switch.Striped (P:=x.P) (n:=x.n) w (block x.n 12) B

theorem route {A B : ∀ x, (f x).Rows} (t : Live (frame p d b) Γ f)
    (hs : ∀ x, (f x).PairRows (A x) (B x) (Γ.mem x)) :
    Work Γ (fun x => (f x).turnIn) (fun x w =>
      (f x).PairBands ((f x).readBand (A x)) ((f x).readBand (B x)) w) := by
  have a := (gapAt 11).scope t
  have c := (gapAt 13).scope t
  have h := (config.scope t).forward (A:=A) a a c (fun x => (hs x).first)
    (fun x => (f x).row_room (by decide : 11<13))
    (fun x => (f x).packed_room (by decide : 11<13))
  apply Work.chain h
  intro Y Δ g v H
  have second y : RowMem.Stored (Δ.mem y) (block (f (g y)).n 12) (B (g y)) := by
    obtain ⟨_,h₁,h₂⟩ := (H y).1
    exact ((hs _).second.left h₁ ((f (g y)).row_room (by decide : 12<13))).right h₂
      ((f (g y)).packed_room (by decide : 11<12))
  have d' := (gapAt 12).scope (t.trans v)
  apply ((config.scope (t.trans v)).forward (A:=fun y => B (g y)) d' d' (c.scope v) second
    (fun y => (f (g y)).row_room (by decide : 12<13))
    (fun y => (f (g y)).packed_room (by decide : 12<13))).post
  intro y w h'
  have h₁ := Region.switch (H y).1 (Recovery.block_mono _ (by decide : 11≤13)) le_rfl
  have h₂ := Region.switch h'.1 (Recovery.block_mono _ (by decide : 12≤13)) le_rfl
  refine ⟨((hs _).stable.trans h₁).next h₂ (by decide),?_,h'.2⟩
  obtain ⟨_,hk⟩ := h₂
  exact (H y).2.left hk ((f (g y)).packed_room (by decide : 11<12))

end

end BSV2.RAM.Main.Job
