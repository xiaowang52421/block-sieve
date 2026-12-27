import BSV2.AppendixScaleFactoryRoute

/-! Read and overwrite just the chosen part of an arbitrary dense
input. Unselected words survive byte for byte, without a dense pass. -/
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

def routed (b l : ℕ) (driver : Bank.Driver) := Cmd.seq (route false false)
  (.seq (.call launchArgs (program b l driver)) (route true false))

noncomputable def routedTime (P : Bank.Plan b) (d : Ports) (F U : ℕ)
    (J : Finset (Fin G)) (S : Finset (Address I)) (xs : List (Layer I E)) (k : ℕ) :=
  routeTime k S.card U+(70+time P d F U J S xs k+routeTime k S.card U)

def Preserves (D : Grid.Layout I) (lo p₀ k U : ℕ) (m v : Mem) : Prop :=
  ∀ i, (i < lo ∨ p₀ ≤ i) → (∀ x : Transit.Point D k U, i≠Transit.addr D p₀ 0 true x) → v i=m i

theorem routed_ok [Fact (1<b)] [NeZero L] (s : Mem) (rev : Bool) (h : Whole J S)
    (hr : RouteRoom P d B L l G F (total I) S.card U xs.length u z f R k p₀)
    (hp : P.Sound) (hb : P.ready m) (hc : Common W C h d m) (hx : Records W C d F m xs)
    (Y : Fin k → Address I × Fin U → V b L) (hy : Transit.WholeData C m p₀ Y) :
    ∃ w, Cmd.Runs m (bootRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U xs.length)
        B (routedTime P d F U J S xs k) w (routed b l P.driver) ∧
      Preserves (home C h) d.directory p₀ k U m w ∧
      Transit.WholeData C w p₀ (Transit.replace (home C h) Y
        (fun i => evaluate (oriented rev (chainMatrix W J (xs.map Layer.piece))) (Y i))) := by
  let g := bootRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U xs.length
  obtain ⟨hi,hq,he,ha,hd,hz,hf⟩ := hr.startup.bounds
  have hdata := hr.startup.full.map.ready.batch.data
  have htop := hr.apart
  obtain ⟨v,hv,hk,hgroup⟩ := collect_ok hr s rev h hc hy
  have keep : ∀ i < d.directory, v i=m i := fun i hi => hk i (Or.inl (by omega))
  have hcv := hc.retain h keep
  have hxv : Records W C d F v xs := by
    intro i hi
    have hslot := (hr.startup.full.map.ready.build.limits hi).1
    unfold width at hslot
    exact (hx i hi).retain (by omega) keep
  have hready := hp.stable hb hk hr.startup.full.map.ready.batch.cache
  have args := launch_args (push s p₀) rev h hr.startup hp hcv
  obtain ⟨w,hw,hwk,hout⟩ := program_ok g rev h hr.startup.full.map.ready hp hready hcv hxv Y hgroup
  have hcw := hcv.retain h (fun i hi => hwk i (Or.inl hi))
  have hyw := hy.retain (v:=w) (fun i hi _ =>
    (hwk i (Or.inr (by omega))).trans (hk i (Or.inr (by omega))))
  obtain ⟨y,hy',hyk,hend⟩ := restore_ok hr s rev h hcw hyw hout
  refine ⟨y,Cmd.seq_ok hv (Cmd.seq_ok (Cmd.call_ok args hw) hy'),?_,hend⟩
  intro i hi hn
  exact (hyk i hn).trans ((hwk i (by omega)).trans (hk i (by omega)))

def pump (b l : ℕ) (driver : Bank.Driver) := Cmd.seq (prime b) (routed b l driver)

theorem pump_ok [Fact (1<b)] [NeZero L] (s : Mem) (rev : Bool) (h : Whole J S)
    (hr : RouteRoom P d B L l G F (total I) S.card U xs.length u z f R k p₀)
    (hp : P.Sound) (hb : P.ready m) (hc : Source W C h d m) (hx : Records W C d.raw F m xs)
    (Y : Fin k → Address I × Fin U → V b L) (hy : Transit.WholeData C m p₀ Y) :
    ∃ w, Cmd.Runs m (bootRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U xs.length)
        B (primeTime U (total I)+routedTime P d F U J S xs k) w (pump b l P.driver) ∧
      Preserves (home C h) d.inv p₀ k U m w ∧
      Transit.WholeData C w p₀ (Transit.replace (home C h) Y
        (fun i => evaluate (oriented rev (chainMatrix W J (xs.map Layer.piece))) (Y i))) := by
  obtain ⟨hi,hq,he,ha,hd,hz,hf⟩ := hr.startup.bounds
  have htop := hr.apart
  obtain ⟨v,hv,hk,hcv,hxv⟩ := prime_ok (push s p₀) rev h hr.startup hc hx
  have hyv := hy.retain (v:=v) (fun i hi _ => hk i (Or.inr (by omega)))
  obtain ⟨w,hw,hwk,hout⟩ := routed_ok s rev h hr hp (hp.stable hb hk hr.startup.full.cache)
    hcv hxv Y hyv
  refine ⟨w,Cmd.seq_ok hv hw,?_,hout⟩
  intro i hi hn
  exact (hwk i (by omega) hn).trans (hk i (by omega))

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
