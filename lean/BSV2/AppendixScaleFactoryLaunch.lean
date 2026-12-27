import BSV2.AppendixGridMirrorScan

/-! Derive the selected cardinality from the final word of the rank
table. This register frame contains no selected cardinality, no compact
strides and no installed descriptor pointers as external parameters. -/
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

def bootRegs (s : Mem) (d : Ports) (q : Replay) (G F N U n : ℕ) :=
  frame s [U,q.lanes,d.inv,d.front,q.bank,d.directory,n,q.data,q.columns,q.gates,
    q.rev.toNat,q.groups,G,F,N,d.radix,d.gate,d.rank,d.mask,d.input,d.tables,
    width G F U,offset G F N U,Grid.reserved N]

def countE := indexE 17 (reg 14)
def deckE := op .add countE (op .mul countE (reg 0))
def pitchE := op .add (reg 22) (op .add (reg 23) (op .sub deckE (reg 23)))
def launchArgs := [reg 0,countE,reg 1,reg 2,reg 3,reg 4,reg 5,reg 6,reg 7,reg 8,reg 9,
  reg 10,reg 11,reg 12,reg 13,reg 14,reg 15,reg 16,reg 17,reg 18,reg 19,reg 20,reg 21,
  pitchE,reg 22]

structure BootRoom (P : Bank.Plan b) (d : Ports) (B L l G F N V U n u z f R k : ℕ) : Prop where
  full : FullRoom P d B L l G F N V U n u z f R k
  radix : d.radix≤d.inv
  widthBound : width G F U≤B
  pitchBound : pitch G F N V U≤B

theorem BootRoom.bounds (hr : BootRoom P d B L l G F N t U n u z f R k) :
    d.inv+U≤d.rank ∧ d.rank+mapSize N≤d.directory ∧ d.directory+n*3≤d.tables ∧
    d.tables≤u ∧ u≤z ∧ z≤f ∧ f≤B := by
  have ha := hr.full.map.ready.start
  have hd := hr.full.map.ready.batch.data
  have hc := hr.full.map.ready.batch.columns
  have hf := hr.full.map.ready.batch.paired
  unfold Ports.block at ha
  exact ⟨hr.full.inverse,hr.full.map.ranks,hr.full.map.ready.build.entries,
    by omega,by omega,by omega,by omega⟩

theorem launch_args [NeZero b] (s : Mem) (rev : Bool) (h : Whole J S)
    (hr : BootRoom P d B L l G F (total I) S.card U n u z f R k)
    (hp : P.Sound) (hc : Common W C h d m) :
    Args m (bootRegs s d (replay P L u z f rev k) G F (total I) U n) B 70
      [U,S.card,L,d.inv,d.front,P.base,d.directory,n,u,z,f,rev.toNat,k,G,F,total I,
        d.radix,d.gate,d.rank,d.mask,d.input,d.tables,width G F U,
        pitch G F (total I) S.card U,offset G F (total I) U] launchArgs := by
  let g := bootRegs s d (replay P L u z f rev k) G F (total I) U n
  obtain ⟨hi,hq,he,ha,hd,hz,hf⟩ := hr.bounds
  have hm := hc.mapping.mask.room
  have hg := hc.gates
  have hx := hc.front
  have hbase := hp.header.trans hr.full.cache
  have hraw := hr.full.inputs
  have hrad := hr.radix
  have hroom := hr.pitchBound
  have hV := hr.full.map.ready.build.selected
  unfold Ports.record at hraw
  unfold mapSize at hq
  unfold pitch at hroom
  have aᵣ (i y : ℕ) (he : g i=y) (hy : y≤B) := slot_ok m i (s:=g) he hy
  have cn := aᵣ 14 (total I) rfl hr.full.map.ready.build.full
  have cr := aᵣ 17 d.rank rfl (by omega)
  have cu := aᵣ 0 U rfl (by omega)
  have co := aᵣ 22 (offset G F (total I) U) rfl (by omega)
  have cs := aᵣ 23 (Grid.reserved (total I)) rfl (by omega)
  have hcount : m (d.rank+total I)=S.card :=
    (hc.mapping.ranks _ (Nat.lt_succ_self _)).trans (home C h).totals.1
  have cv : Runs m g B 4 S.card countE := read_ok (add_ok cr cn (by omega)) hcount hV
  have cdeck := add_ok cv (mul_ok cv cu (by omega)) (by omega)
  have hm' := add_ok cs (sub_ok cdeck cs) (by omega)
  have cp : Runs m g B 18 (pitch G F (total I) S.card U) pitchE := by
    have hp' := add_ok co hm' (by omega)
    rwa [show pitch G F (total I) S.card U=offset G F (total I) U+
      (Grid.reserved (total I)+(S.card+S.card*U-Grid.reserved (total I))) by unfold pitch;omega]
  have cL := aᵣ 1 L rfl hr.full.map.ready.batch.fit.space.lanes
  have ck := aᵣ 11 k rfl hr.full.map.ready.batch.count
  have cf := aᵣ 13 F rfl hr.full.map.ready.build.stride
  have cw := aᵣ 21 (width G F U) rfl hr.widthBound
  have crev := aᵣ 10 rev.toNat rfl (rev.toNat_le.trans (by omega))
  exact .cons cu (.cons cv (.cons cL (.cons (aᵣ 2 d.inv rfl (by omega))
    (.cons (aᵣ 3 d.front rfl (by omega)) (.cons (aᵣ 4 P.base rfl (by omega))
      (.cons (aᵣ 5 d.directory rfl (by omega)) (.cons (aᵣ 6 n rfl (by omega))
        (.cons (aᵣ 7 u rfl (by omega)) (.cons (aᵣ 8 z rfl (by omega)) (.cons (aᵣ 9 f rfl hf)
          (.cons crev (.cons ck (.cons (aᵣ 12 G rfl (by omega)) (.cons cf (.cons cn
            (.cons (aᵣ 15 d.radix rfl (by omega)) (.cons (aᵣ 16 d.gate rfl (by omega))
              (.cons cr (.cons (aᵣ 18 d.mask rfl (by omega)) (.cons (aᵣ 19 d.input rfl (by omega))
                (.cons (aᵣ 20 d.tables rfl (by omega)) (.cons cw (.cons cp
                  (.cons co .nil))))))))))))))))))))))))

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
