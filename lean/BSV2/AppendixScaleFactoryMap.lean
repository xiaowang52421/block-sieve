import BSV2.AppendixScaleFactoryRun

/-! Generate the common rank and inverse map once, before entering the
layer loop. No rank or inverse table is part of the external input. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize)
variable {b B U l G F N t p e i n : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {d : Ports} {xs : List (Layer I E)} {P : Bank.Plan b} {L u z f R k : ℕ}

def Ports.before (d : Ports) := {d with directory := d.rank}

structure Inputs (W : PowerVec (ZMod b) E U) (C : Radix.Letters I) (h : Whole J S)
    (d : Ports) (m : Mem) : Prop where
  mask : Grid.Mask (home C h) m d.mask d.rank
  gates : d.gate+G ≤ d.rank
  gate : ∀ i : Fin G, m (d.gate+i.val)=if i∈J then 1 else 0
  tables : Tables m d.inv d.front U W.relation
  inverse : d.inv+U ≤ d.rank
  front : d.front+U ≤ d.rank

theorem Inputs.promote (h : Whole J S) (hc : Inputs W C h d m)
    (hm : Mapping (home C h) v d.mask d.rank)
    (hbound : d.rank+mapSize (total I)≤d.directory)
    (hk : Keeps d.rank (mapSize (total I)) m v) : Common W C h d v := by
  have hg := hc.gates
  refine ⟨hm,hbound,by omega,?_,hc.tables.transfer hk hc.inverse hc.front,
    hc.inverse.trans (by omega),hc.front.trans (by omega)⟩
  intro i
  rw [hk _ (Or.inl (by omega)),hc.gate]

omit [∀ i, DecidableEq (I i)] in
theorem Records.promote (hx : Records W C d.before F m xs)
    (hr : d.record G F U xs.length ≤ d.rank) (hd : d.rank ≤ d.directory)
    (hk : ∀ j < d.rank, v j=m j) : Records W C d F v xs := by
  intro i hi
  have hp : d.record G F U i < d.rank := by
    have hmul := Nat.mul_le_mul_right (width G F U) hi
    rw [Nat.succ_mul] at hmul
    have hw : 0<width G F U := by unfold width;omega
    unfold Ports.record at hr ⊢
    omega
  have ha := (hx i hi).retain hp hk
  generalize xs[i]=x at ha ⊢
  cases x with
  | mono M =>
    have a := ha.2.sizes
    exact ⟨ha.1,⟨⟨a.room.trans hd,a.bound,a.reads⟩,ha.2.sources.trans hd,
      ha.2.factors.trans hd,ha.2.letter,ha.2.coeff⟩⟩
  | shear M =>
    have a := ha.2.arities
    exact ⟨ha.1,⟨⟨a.room.trans hd,a.bound,a.reads⟩,ha.2.room.trans hd,ha.2.entries⟩⟩

structure MapRoom (P : Bank.Plan b) (d : Ports) (B L l G F N V U n u z f R k : ℕ) : Prop where
  ready : Ready P d B L l G F N V U n u z f R k
  cache : P.stop≤d.rank
  inputs : d.record G F U n≤d.rank
  ranks : d.rank+mapSize N≤d.directory

def mapped (b l : ℕ) (driver : Bank.Driver) :=
  Cmd.seq (.call [reg 19,reg 18,reg 15] Grid.Moves.mapCode) (program b l driver)

noncomputable def mappedTime (P : Bank.Plan b) (d : Ports) (F U : ℕ)
    (J : Finset (Fin G)) (S : Finset (Address I)) (xs : List (Layer I E)) (k : ℕ) :=
  6+Grid.Moves.mapTime (total I)+time P d F U J S xs k

theorem mapped_ok [Fact (1<b)] [NeZero L] (s : Mem) (rev : Bool) (h : Whole J S)
    (hr : MapRoom P d B L l G F (total I) S.card U xs.length u z f R k)
    (hp : P.Sound) (hb : P.ready m) (hc : Inputs W C h d m)
    (hx : Records W C d.before F m xs)
    (Y : Fin k → Address I × Fin U → V b L)
    (hy : Groups (encoding (home C h)) m u (fun i => gather (home C h) (Y i))) :
    ∃ w, Cmd.Runs m (regs s d (replay P L u z f rev k) G F (total I) S.card U xs.length)
        B (mappedTime P d F U J S xs k) w (mapped b l P.driver) ∧
      Untouched d.rank (z+footprint S.card U z f R) m w ∧
      Groups (encoding (home C h)) w u (fun i => gather (home C h)
        (evaluate (oriented rev (chainMatrix W J (xs.map Layer.piece))) (Y i))) := by
  let g := regs s d (replay P L u z f rev k) G F (total I) S.card U xs.length
  have ha := hr.ready.start
  have he := hr.ready.build.entries
  have hd := hr.ready.batch.data
  have hz := hr.ready.batch.mono
  have hm := hc.mask.room
  have hq := hr.ranks
  unfold Ports.block at ha
  unfold entryAt at he
  obtain ⟨v,hv,hk,hmap⟩ := Grid.Moves.map_ok (B:=B) g hc.mask le_rfl (by omega)
  have args : Args m g B 6 [d.mask,d.rank,total I] [reg 19,reg 18,reg 15] :=
    .cons (slot_ok m 19 (x:=d.mask) rfl (by omega)) (.cons (slot_ok m 18 (x:=d.rank) rfl
      (by omega)) (.cons (slot_ok m 15 rfl hr.ready.build.full) .nil))
  have hcv := hc.promote h hmap hq hk
  have hxv := hx.promote hr.inputs (by omega) (v:=v) (fun j hj => hk j (Or.inl hj))
  have hyv := hy.retain (v:=v) (fun j hj _ => hk j (Or.inr (by omega)))
  obtain ⟨w,hw,hwk,hout⟩ := program_ok s rev h hr.ready hp (hp.stable hb hk hr.cache)
    hcv hxv Y hyv
  refine ⟨w,Cmd.seq_ok (Cmd.call_ok args hv) hw,?_,hout⟩
  intro j hj
  exact (hwk j (by omega)).trans (hk j (by omega))

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
