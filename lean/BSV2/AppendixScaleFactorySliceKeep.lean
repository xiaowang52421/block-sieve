import BSV2.AppendixScaleFactorySliceRun

/-! Every completed portion leaves the bank, the signed reference,
the polynomial and all raw tick rows available for the next call. -/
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

variable {A : ∀ i, ℕ → Sync.Tick E (I i)}

omit [∀ i, DecidableEq (I i)] in
theorem TickSeed.retain (hx : TickSeed W C T A (board a G F (total I) U (2*n) k) F n m)
    (hk : ∀ j < (board a G F (total I) U (2*n) k).mirror, v j=m j) :
    TickSeed W C T A (board a G F (total I) U (2*n) k) F n v := by
  let w := board a G F (total I) U (2*n) k
  let q := {w.ports with directory := w.mirror}
  have hlen : q.record G F U (layers A n).length≤w.mirror := by rw [layers_length]; exact le_rfl
  have hrec : Records W C q F v (layers A n) :=
    (Records.promote (d:={q with rank := w.mirror}) (hx.seed.records.rank w.mirror)
      hlen le_rfl hk).rank q.rank
  have hf : w.ports.front+U≤w.mirror := hx.seed.front
  refine ⟨hx.reference.transfer hk,fun j => ?_,hrec.tickRows⟩
  exact (hk _ ((Nat.add_lt_add_left j.isLt _).trans_le hf)).trans (hx.polynomial j)

theorem Untouched.keeps {i h : ℕ} (hkeep : Untouched i h m v) :
    Keeps i (h-i) m v := by
  intro j hj
  exact hkeep _ (by omega)

theorem Untouched.join {i h : ℕ} {w : Mem} (hx : Untouched i h m v) (hy : Untouched i h v w) :
    Untouched i h m w := fun j hj => (hy j hj).trans (hx j hj)

namespace Slice

structure Resident (P : Bank.Plan b) (W : PowerVec (ZMod b) E U) (C : Radix.Letters I)
    (T : ∀ i, Sync.Match (I i)) (A : ∀ i, ℕ → Sync.Tick E (I i)) (w : Board)
    (F n : ℕ) (m : Mem) : Prop where
  ready : P.ready m
  inputs : TickSeed W C T A w F n m

omit [∀ i, DecidableEq (I i)] in
theorem Resident.retain {z : ℕ} (h : Resident P W C T A (board a G F (total I) U (2*n) k) F n m)
    (hp : P.Sound) (hb : P.stop≤a)
    (hk : Untouched (board a G F (total I) U (2*n) k).mirror z m v) :
    Resident P W C T A (board a G F (total I) U (2*n) k) F n v := by
  have ha := (board_memory a G F (total I) U (2*n) k 0).1
  exact ⟨hp.stable h.ready hk.keeps (hb.trans (ha.trans (Nat.le_add_right ..))),
    h.inputs.retain (fun j hj => hk j (Or.inl hj))⟩

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

