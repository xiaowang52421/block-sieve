import BSV2.AppendixScaleFactorySliceMode

/-! One tag pass per whole invocation, shared between the two portions. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize)
open Gen.Emit.Grid.Clock.Mirror (weights)
variable {b B U l G F N t p e i n : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {d : Ports} {xs : List (Layer I E)} {P : Bank.Plan b} {L u z f R k : ℕ}
variable {T : ∀ i, Sync.Match (I i)} {a j D ell o g p₀ : ℕ}
variable {A : ∀ i, ℕ → Sync.Tick E (I i)} {M : Tensor.Family I E}
variable {A₀ q : ℕ} {α : ℝ}
namespace Slice

theorem Bounds.frame [Fact (1<b)] [NeZero L]
    (h : Bounds P B L l a G F N U n k R D j ell) :
    Planes.Space b L B ∧ N≤B ∧ U≤B ∧ k≤B ∧ buf a G F N U n k R+k*(U*N)≤B := by
  obtain ⟨hs,hd⟩ := max_le_iff.mp h.room
  have hr := board_room h.size le_rfl h.order h.radix h.unit h.base h.capacity h.width h.index hs
  have hb := hr.core.full.map.ready
  obtain ⟨hi,hq,he,ha,hg,hz,hf⟩ := hr.core.bounds
  exact ⟨hb.batch.fit.space,hb.build.full,by omega,hb.batch.count,hd⟩

namespace Mode
variable (op : Mode)

def tagged (b l : ℕ) (driver : Bank.Driver) := Cmd.seq tagAll (op.code b l driver)

theorem tagged_ok [Fact (1<b)] [NeZero L] (s : Mem) (neg adj rev : Bool)
    (h : Bounds P B L l a G F (total I) U n k R D j ell)
    (hb : P.ready m)
    (hx : BareSeed W C T A (board a G F (total I) U (2*n) k) F n m)
    (hm : ∀ i, Sync.run (A i) n=(M i).mulVec)
    (Y : Batch I b U k L) (hy : Transit.WholeData C m (buf a G F (total I) U n k R) Y) :
    let w := board a G F (total I) U (2*n) k
    let p' := buf a G F (total I) U n k R
    let frame₀ := start (push s adj.toNat) P a L G F (total I) U n k R D j ell neg (direction adj rev)
    ∃ v, Cmd.Runs m frame₀ B (tagTime n+op.measured P A (weights T neg) a F U n k D j ell)
        v (op.tagged b l P.driver) ∧
      Untouched w.ports.input (p'+k*(U*total I)) m v ∧
      Resident P W C T A w F n v ∧
      Transit.WholeData C v p' (op.apply W M (weights T neg) (chunk G D j) ell adj rev Y) := by
  let w := board a G F (total I) U (2*n) k
  let p' := buf a G F (total I) U n k R
  let frame₀ := start (push s adj.toNat) P a L G F (total I) U n k R D j ell neg (direction adj rev)
  obtain ⟨ha,he,hz⟩ := board_memory a G F (total I) U (2*n) k R
  have hstop : w.mirror≤p' := hz
  have hroom : p'+k*(U*total I)≤B := h.frame.2.2.2.2
  have hh : 2≤B := (show 2≤2^32 by decide).trans ((le_max_left ..).trans
    ((le_max_right ..).trans ((le_max_left ..).trans ((le_max_left ..).trans (max_le_iff.mp h.room).1))))
  have htags : w.ports.record G F U (2*n)≤B := hstop.trans ((Nat.le_add_right ..).trans hroom)
  obtain ⟨v,hv,hk⟩ := tag_ok m frame₀ rfl rfl rfl htags hh
  have hlow : w.ports.input≤w.mirror := Nat.le_add_right ..
  have hu : w.ports.input+2*n*width G F U≤p' := hstop
  have hr : Resident P W C T A w F n v :=
    ⟨h.sound.stable hb hk.keeps (h.base.trans ha),hx.tagged hk⟩
  have hy' := hy.retain (v:=v) (fun i hi _ => hk.keeps i (Or.inr (hu.trans hi)))
  obtain ⟨z,hz,hzk,hzr,hout⟩ := op.code_ok s neg adj rev h hr hm Y hy'
  refine ⟨z,Cmd.seq_ok hv hz,?_,hzr,hout⟩
  intro i hi
  exact (hzk i (hi.imp_left (fun hj => hj.trans_le hlow))).trans
    (hk.keeps i (hi.imp_right (fun hj => hu.trans ((Nat.le_add_right ..).trans hj))))

end Mode

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

