import BSV2.AppendixScaleFactoryMap

/-! Begin with just the relation, grid mask, gates and raw layer rows.
The reciprocal computation and rank construction are part of execution. -/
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

def Ports.raw (d : Ports) := {d with directory := d.inv}

structure Source (W : PowerVec (ZMod b) E U) (C : Radix.Letters I) (h : Whole J S)
    (d : Ports) (m : Mem) : Prop where
  mask : Grid.Mask (home C h) m d.mask d.inv
  gates : d.gate+G ≤ d.inv
  gate : ∀ i : Fin G, m (d.gate+i.val)=if i∈J then 1 else 0
  polynomial : Raw m d.front (Monic.forward W.relation U)
  front : d.front+U ≤ d.inv

structure FullRoom (P : Bank.Plan b) (d : Ports) (B L l G F N V U n u z f R k : ℕ) : Prop where
  map : MapRoom P d B L l G F N V U n u z f R k
  cache : P.stop≤d.inv
  inputs : d.record G F U n≤d.inv
  inverse : d.inv+U≤d.rank

def full (b l : ℕ) (driver : Bank.Driver) :=
  Cmd.seq (.call [reg 0,reg 4,reg 3] (inverseSeries b)) (mapped b l driver)

noncomputable def fullTime (P : Bank.Plan b) (d : Ports) (F U : ℕ)
    (J : Finset (Fin G)) (S : Finset (Address I)) (xs : List (Layer I E)) (k : ℕ) :=
  6+inverseTime U+mappedTime P d F U J S xs k

omit [∀ i, DecidableEq (I i)] in
theorem Records.rank (r : ℕ) (hx : Records W C d F m xs) :
    Records W C {d with rank := r} F m xs := by
  intro i hi
  have ha := hx i hi
  generalize xs[i]=x at ha ⊢
  cases x <;> exact ha

theorem full_ok [Fact (1<b)] [NeZero L] (s : Mem) (rev : Bool) (h : Whole J S)
    (hr : FullRoom P d B L l G F (total I) S.card U xs.length u z f R k)
    (hp : P.Sound) (hb : P.ready m) (hc : Source W C h d m)
    (hx : Records W C d.raw F m xs)
    (Y : Fin k → Address I × Fin U → V b L)
    (hy : Groups (encoding (home C h)) m u (fun i => gather (home C h) (Y i))) :
    ∃ w, Cmd.Runs m (regs s d (replay P L u z f rev k) G F (total I) S.card U xs.length)
        B (fullTime P d F U J S xs k) w (full b l P.driver) ∧
      Untouched d.inv (z+footprint S.card U z f R) m w ∧
      Groups (encoding (home C h)) w u (fun i => gather (home C h)
        (evaluate (oriented rev (chainMatrix W J (xs.map Layer.piece))) (Y i))) := by
  let g := regs s d (replay P L u z f rev k) G F (total I) S.card U xs.length
  have ha := hr.map.ready.start
  have he := hr.map.ready.build.entries
  have hd := hr.map.ready.batch.data
  have hz := hr.map.ready.batch.mono
  have hq := hr.map.ranks
  have hi := hr.inverse
  have hf := hc.front
  have hu := hr.map.ready.batch.fit.order
  unfold Ports.block at ha
  unfold entryAt at he
  obtain ⟨v,hv,hk,ht⟩ := Machine.prepare g hr.map.ready.batch.fit.modulus hc.polynomial hf
    (by omega) (W.relation_monic (by omega)).2
  have args : Args m g B 6 [U,d.front,d.inv] [reg 0,reg 4,reg 3] :=
    .cons (slot_ok m 0 (x:=U) rfl (by omega)) (.cons (slot_ok m 4 (x:=d.front) rfl
      (by omega)) (.cons (slot_ok m 3 (x:=d.inv) rfl (by omega)) .nil))
  have keep : ∀ j < d.inv, v j=m j := fun j hj => hk _ (Or.inl hj)
  have hcv : Inputs W C h d v := by
    have hg := hc.gates
    refine ⟨(hc.mask.transfer keep).extend (by omega),by omega,?_,ht,hi,by omega⟩
    intro i
    rw [keep _ (by omega),hc.gate]
  have hxv : Records W C d.before F v xs :=
    (Records.promote (d:={d.before with rank := d.inv}) (hx.rank d.inv)
      hr.inputs (show d.inv≤d.rank by omega) keep).rank d.rank
  have hyv := hy.retain (v:=v) (fun j hj _ => hk j (Or.inr (by omega)))
  obtain ⟨w,hw,hwk,hout⟩ := mapped_ok s rev h hr.map hp (hp.stable hb hk hr.cache)
    hcv hxv Y hyv
  refine ⟨w,Cmd.seq_ok (Cmd.call_ok args hv) hw,?_,hout⟩
  intro j hj
  exact (hwk j (by omega)).trans (hk j (by omega))

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
