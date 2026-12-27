import BSV2.AppendixScaleTransitAccess

/-! A dense array begins at p₀, above all scratch. Read the live
length from the rank table and derive both transfer counts at runtime. -/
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
open Grid.Clock (extent Rows)
open Grid.Clock.Mirror (weights)
variable {T : ∀ i, Sync.Match (I i)} {a j D ell o g : ℕ}
open Grid.Moves (inverseAt)
variable {p₀ : ℕ}

def backE := op .add (op .add (reg 17) (reg 14)) (lit 1)
def sizeE := op .mul (reg 11) (op .mul countE (reg 0))
def routeArgs := [reg 0,countE,reg 14,reg 24,reg 7,backE,sizeE,reg 1]
def route (side erase : Bool) := Cmd.call routeArgs (Transit.move side erase)
def routeTime (k V U : ℕ) := 30+Transit.moveTime k V U

structure RouteRoom (P : Bank.Plan b) (d : Ports) (B L l G F N V U n u z f R k p₀ : ℕ) : Prop where
  startup : BootRoom P d B L l G F N V U n u z f R k
  apart : z+footprint V U z f R≤p₀
  array : p₀+k*(U*N)≤B

variable (hr : RouteRoom P d B L l G F (total I) S.card U n u z f R k p₀)
include hr

omit [∀ i, DecidableEq (I i)] in
theorem RouteRoom.transfer :
    Transit.Room B (total I) S.card U k (inverseAt d.rank (total I)) u p₀ := by
  obtain ⟨_,hq,he,ha,_,_,_⟩ := hr.startup.bounds
  have hd := hr.startup.full.map.ready.batch.data
  have hf := hr.apart
  exact ⟨by unfold inverseAt;unfold mapSize at hq;omega,by omega,hr.array⟩

theorem route_args [NeZero b] (s : Mem) (rev : Bool) (h : Whole J S)
    (hc : Common W C h d m) :
    Args m (bootRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U n) B 30
      [U,S.card,total I,p₀,u,inverseAt d.rank (total I),k*(S.card*U),L] routeArgs := by
  let g := bootRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U n
  obtain ⟨hi,hq,he,ha,hd,hz,hf⟩ := hr.startup.bounds
  have hpeak := hr.array
  have hroom := hr.startup.pitchBound
  have hV := hr.startup.full.map.ready.build.selected
  have hdata := hr.startup.full.map.ready.batch.data
  unfold pitch at hroom
  unfold mapSize at hq
  have aᵣ (i y : ℕ) (he : g i=y) (hy : y≤B) := slot_ok m i (s:=g) he hy
  have cn := aᵣ 14 (total I) rfl hr.startup.full.map.ready.build.full
  have cr := aᵣ 17 d.rank rfl (by omega)
  have cu := aᵣ 0 U rfl (by omega)
  have cL := aᵣ 1 L rfl hr.startup.full.map.ready.batch.fit.space.lanes
  have ck := aᵣ 11 k rfl hr.startup.full.map.ready.batch.count
  have hcount : m (d.rank+total I)=S.card :=
    (hc.mapping.ranks _ (Nat.lt_succ_self _)).trans (home C h).totals.1
  have cv : Runs m g B 4 S.card countE := read_ok (add_ok cr cn (by omega)) hcount hV
  have cb := add_ok (add_ok cr cn (by omega)) (lit_ok m g (show 1≤B by omega)) (by omega)
  have cs := mul_ok ck (mul_ok cv cu (by omega)) (by omega)
  exact .cons cu (.cons cv (.cons cn (.cons (aᵣ 24 p₀ rfl (by omega))
    (.cons (aᵣ 7 u rfl (by omega)) (.cons cb (.cons cs (.cons cL .nil)))))))

theorem collect_ok [NeZero b] (s : Mem) (rev : Bool) (h : Whole J S)
    (hc : Common W C h d m) {Y : Fin k → Address I × Fin U → V b L}
    (hy : Transit.WholeData C m p₀ Y) :
    ∃ v, Cmd.Runs m (bootRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U n)
        B (routeTime k S.card U) v (route false false) ∧
      Keeps u (k*(S.card*U)) m v ∧
      Groups (encoding (home C h)) v u (fun i => gather (home C h) (Y i)) := by
  let g := bootRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U n
  obtain ⟨v,hv,hk,hout⟩ := Transit.collect_ok hr.transfer g hr.startup.full.map.ready.batch.fit.space
    hc.mapping.back hy
  exact ⟨v,Cmd.call_ok (route_args hr s rev h hc) hv,hk,hout⟩

theorem restore_ok [NeZero b] (s : Mem) (rev : Bool) (h : Whole J S)
    (hc : Common W C h d m) {Y Z : Fin k → Address I × Fin U → V b L}
    (hy : Transit.WholeData C m p₀ Y)
    (hz : Groups (encoding (home C h)) m u (fun i => gather (home C h) (Z i))) :
    ∃ v, Cmd.Runs m (bootRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U n)
        B (routeTime k S.card U) v (route true false) ∧
      Transit.Elsewhere (home C h) p₀ u k U true m v ∧
      Transit.WholeData C v p₀ (Transit.replace (home C h) Y Z) := by
  let g := bootRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U n
  obtain ⟨v,hv,hk,hout⟩ := Transit.restore_ok hr.transfer g hr.startup.full.map.ready.batch.fit.space
    hc.mapping.back hy hz
  exact ⟨v,Cmd.call_ok (route_args hr s rev h hc) hv,hk,hout⟩

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
