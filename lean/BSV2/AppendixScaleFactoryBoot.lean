import BSV2.AppendixScaleFactoryLaunch

/-! Only the raw dimensions, generic pointers and group count are in
the register frame. The selected size is measured after building the map. -/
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

def prime (b : ℕ) := Cmd.seq (.call [reg 0,reg 3,reg 2] (inverseSeries b))
  (.call [reg 18,reg 17,reg 14] Grid.Moves.mapCode)
def primeTime (U N : ℕ) := 12+inverseTime U+Grid.Moves.mapTime N
def boot (b l : ℕ) (driver : Bank.Driver) := Cmd.seq (prime b)
  (.call launchArgs (program b l driver))

noncomputable def bootTime (P : Bank.Plan b) (d : Ports) (F U : ℕ)
    (J : Finset (Fin G)) (S : Finset (Address I)) (xs : List (Layer I E)) (k : ℕ) :=
  fullTime P d F U J S xs k+70

theorem prime_ok [Fact (1<b)] (s : Mem) (rev : Bool) (h : Whole J S)
    (hr : BootRoom P d B L l G F (total I) S.card U xs.length u z f R k)
    (hc : Source W C h d m) (hx : Records W C d.raw F m xs) :
    ∃ v, Cmd.Runs m (bootRegs s d (replay P L u z f rev k) G F (total I) U xs.length)
        B (primeTime U (total I)) v (prime b) ∧
      Keeps d.inv (d.directory-d.inv) m v ∧ Common W C h d v ∧ Records W C d F v xs := by
  let g := bootRegs s d (replay P L u z f rev k) G F (total I) U xs.length
  obtain ⟨hi,hq,he,ha,hd,hz,hf⟩ := hr.bounds
  have hm := hc.mask.room
  have hpoly := hc.front
  have fit := hr.full.map.ready.batch.fit
  have hu := fit.order
  obtain ⟨v,hv,hk,ht⟩ := Machine.prepare g fit.modulus hc.polynomial hpoly
    (by omega) (W.relation_monic (by omega)).2
  have args₁ : Args m g B 6 [U,d.front,d.inv] [reg 0,reg 3,reg 2] :=
    .cons (slot_ok m 0 (x:=U) rfl (by omega)) (.cons (slot_ok m 3 (x:=d.front) rfl
      (by omega)) (.cons (slot_ok m 2 (x:=d.inv) rfl (by omega)) .nil))
  have keep : ∀ j < d.inv, v j=m j := fun j hj => hk _ (Or.inl hj)
  have hcv : Inputs W C h d v := by
    have hg := hc.gates
    refine ⟨(hc.mask.transfer keep).extend (by omega),by omega,?_,ht,hi,by omega⟩
    intro i
    rw [keep _ (by omega),hc.gate]
  obtain ⟨w,hw,hwk,hmap⟩ := Grid.Moves.map_ok (B:=B) g hcv.mask le_rfl (by omega)
  have args₂ : Args v g B 6 [d.mask,d.rank,total I] [reg 18,reg 17,reg 14] :=
    .cons (slot_ok v 18 (x:=d.mask) rfl (by omega)) (.cons (slot_ok v 17 (x:=d.rank) rfl
      (by omega)) (.cons (slot_ok v 14 rfl hr.full.map.ready.build.full) .nil))
  have keep' : Keeps d.inv (d.directory-d.inv) m w := by
    intro i hi'
    rw [hwk _ (by omega),hk _ (by omega)]
  have hwx : Records W C d F w xs :=
    (Records.promote (d:={d with rank := d.inv}) (hx.rank d.inv) hr.full.inputs
      (show d.inv≤d.directory by omega) (v:=w) (fun i hi' => keep' i (Or.inl hi'))).rank d.rank
  exact ⟨w,(Cmd.seq_ok (Cmd.call_ok args₁ hv) (Cmd.call_ok args₂ hw)).mono
    (by unfold primeTime;omega),keep',hcv.promote h hmap hq hwk,hwx⟩

theorem boot_ok [Fact (1<b)] [NeZero L] (s : Mem) (rev : Bool) (h : Whole J S)
    (hr : BootRoom P d B L l G F (total I) S.card U xs.length u z f R k)
    (hp : P.Sound) (hb : P.ready m) (hc : Source W C h d m) (hx : Records W C d.raw F m xs)
    (Y : Fin k → Address I × Fin U → V b L)
    (hy : Groups (encoding (home C h)) m u (fun i => gather (home C h) (Y i))) :
    ∃ w, Cmd.Runs m (bootRegs s d (replay P L u z f rev k) G F (total I) U xs.length)
        B (bootTime P d F U J S xs k) w (boot b l P.driver) ∧
      Untouched d.inv (z+footprint S.card U z f R) m w ∧
      Groups (encoding (home C h)) w u (fun i => gather (home C h)
        (evaluate (oriented rev (chainMatrix W J (xs.map Layer.piece))) (Y i))) := by
  let g := bootRegs s d (replay P L u z f rev k) G F (total I) U xs.length
  obtain ⟨hi,hq,he,ha,hd,hz,hf⟩ := hr.bounds
  obtain ⟨v,hv,hk,hcv,hxv⟩ := prime_ok s rev h hr hc hx
  have hyv := hy.retain (v:=v) (fun j hj _ => hk j (Or.inr (by omega)))
  have args := launch_args s rev h hr hp hcv
  obtain ⟨w,hw,hwk,hout⟩ := program_ok g rev h hr.full.map.ready hp
    (hp.stable hb hk hr.full.cache) hcv hxv Y hyv
  refine ⟨w,(Cmd.seq_ok hv (Cmd.call_ok args hw)).mono ?_,?_,hout⟩
  · unfold bootTime fullTime mappedTime primeTime
    omega
  · intro j hj
    exact (hwk j (by omega)).trans (hk j (by omega))

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
