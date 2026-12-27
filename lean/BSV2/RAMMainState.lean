import BSV2.RAMRowPorts

/-! The frame for one component of the main term. The input modulus
and the modulus in the packed words are separate. No part of the
polynomial time allowed to precomputation is available per word. -/
namespace BSV2.RAM.Main
open Wave Boundary Cost Appendix.Gen.Emit
open Recovery (context block gap)
variable {b p d i : ℕ} [hp : Fact p.Prime]

structure Job (p d b : ℕ) [Fact p.Prime] extends Gen.Case p where
  B : ℕ
  space : Recovery.Space n b S B
  F : ℕ → ZMod b
  G : ℕ → ZMod b
  prior : Recovery.Finished m space.labels F G
  tables : Gen.Tables ok d m
  large : RowMem.factor (p^(d+1)) ≤ n

namespace Job

noncomputable section

def P (x : Job p d b) := x.ok.layout
def lanes (x : Job p d b) := Boundary.lanes (p^(d+1)) (H x.n)
def level (x : Job p d b) := laneExp (p^(d+1)) (H x.n)
def span (x : Job p d b) := RowMem.count x.n x.P x.lanes
def given (x : Job p d b) := first x.space.labels
def wanted (x : Job p d b) := last x.space.labels

def frame (p d b : ℕ) [Fact p.Prime] : Frame (Job p d b) where
  control := ⟨fun _ => 2,fun _ => le_rfl⟩
  words := ⟨fun x => x.n+2,fun _ => Nat.le_add_left ..⟩
  le _ := Nat.le_add_left ..
  mem x := x.m
  regs x := RowMem.regs x.s x.a x.n (p^(d+1)) x.P

def atBlock (i : ℕ) (x : Job p d b) := block x.n i
def tagA (x : Job p d b) := Recovery.first x.n x.S
def tagC (x : Job p d b) := Recovery.last x.n x.S

theorem two (p d : ℕ) [h : Fact p.Prime] : 2 ≤ p^(d+1) :=
  Nat.one_lt_pow (Nat.succ_ne_zero _) h.out.one_lt

theorem span_bound (x : Job p d b) : x.span ≤ RowMem.factor (p^(d+1))*x.n.sqrt :=
  RowMem.row_limit x.ok (two ..)

theorem fits (x : Job p d b) : x.span ≤ gap x.n :=
  RowMem.row_fits x.ok (two ..) x.large

theorem height_bound (x : Job p d b) : H x.n ≤ x.n :=
  (height_le x.space.labels.posN).trans (Nat.sqrt_le_self _)

theorem beforeC (x : Job p d b) : x.tagC+x.n.sqrt ≤ block x.n 0 :=
  x.space.tags.2.trans ((Recovery.before_high _).trans (Recovery.before_blocks _))

theorem beforeA (x : Job p d b) : x.tagA+x.n.sqrt ≤ block x.n 0 :=
  (Nat.le_add_right x.tagC x.n.sqrt).trans x.beforeC

theorem block_wide (hi : i≤14) : Wide (frame p d b) (atBlock i) :=
  ⟨50,fun x => (Recovery.block_mono x.n hi).trans (Recovery.blocks_fit le_rfl)⟩

theorem address (hi : i<14) : Frozen (frame p d b) (atBlock i) :=
  .reg (i+16) (block_wide hi.le) fun x => RowMem.addr x.s x.a x.n (p^(d+1)) x.P hi

theorem labelsA : Frozen (frame p d b) tagA :=
  .reg 10 ((block_wide (by decide : 0≤14)).mono fun x =>
    (Nat.le_add_right ..).trans x.beforeA) fun _ => rfl

theorem labelsC : Frozen (frame p d b) tagC :=
  .reg 11 ((block_wide (by decide : 0≤14)).mono fun x =>
    (Nat.le_add_right ..).trans x.beforeC) fun _ => rfl

end
end Job
end BSV2.RAM.Main
