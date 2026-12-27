import BSV2.AppendixScaleFactoryBlank

/-! Gather before blanking, then restore exactly the selected rows.
This order realizes the actual row projection even for empty hits. -/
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

def padded (b l : ℕ) (driver : Bank.Driver) := Cmd.seq (route false false)
  (.seq (.call launchArgs (program b l driver)) (.seq blank (route true false)))

theorem padded_ok [Fact (1<b)] [NeZero L] (s : Mem) (rev : Bool) (h : Whole J S)
    (hr : RouteRoom P d B L l G F (total I) S.card U xs.length u z f R k p₀)
    (hp : P.Sound) (hb : P.ready m) (hc : Common W C h d m) (hx : Records W C d F m xs)
    (Y : Fin k → Address I × Fin U → V b L) (hy : Transit.WholeData C m p₀ Y) :
    ∃ w, Cmd.Runs m (bootRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U xs.length)
        B (routedTime P d F U J S xs k+blankTime (total I) U k) w (padded b l P.driver) ∧
      Untouched d.directory (p₀+k*(U*total I)) m w ∧
      Transit.WholeData C w p₀ (Transit.replace (home C h) 0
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
  obtain ⟨q,hq',hqk,hzero⟩ := blank_ok s rev hr C w
  have hcq := hcv.retain h (v:=q) (fun j hj =>
    (hqk j (Or.inl (by omega))).trans (hwk j (Or.inl hj)))
  have hgroup' := hout.retain (v:=q) (fun j _ hj => hqk j (Or.inl (by
    change j<u+k*(S.card*U) at hj
    omega)))
  obtain ⟨y,hy',hyk,hend⟩ := restore_ok hr s rev h hcq hzero hgroup'
  refine ⟨y,(Cmd.seq_ok hv (Cmd.seq_ok (Cmd.call_ok args hw)
    (Cmd.seq_ok hq' hy'))).mono (by unfold routedTime;omega),?_,hend⟩
  intro i hi'
  refine (hyk i ?_).trans ((hqk i (by omega)).trans
    ((hwk i (by omega)).trans (hk i (by omega))))
  intro x hx
  have ht := Transit.dense_bounds (home C h).letters p₀ x.1 x.2.1.val x.2.2
  change i=Transit.dense (home C h).letters p₀ x.1 x.2.1.val x.2.2 at hx
  omega

def paddedPump (b l : ℕ) (driver : Bank.Driver) := Cmd.seq (prime b) (padded b l driver)

theorem paddedPump_ok [Fact (1<b)] [NeZero L] (s : Mem) (rev : Bool) (h : Whole J S)
    (hr : RouteRoom P d B L l G F (total I) S.card U xs.length u z f R k p₀)
    (hp : P.Sound) (hb : P.ready m) (hc : Source W C h d m) (hx : Records W C d.raw F m xs)
    (Y : Fin k → Address I × Fin U → V b L) (hy : Transit.WholeData C m p₀ Y) :
    ∃ w, Cmd.Runs m (bootRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U xs.length)
        B (primeTime U (total I)+ (routedTime P d F U J S xs k+blankTime (total I) U k)) w (paddedPump b l P.driver) ∧
      Untouched d.inv (p₀+k*(U*total I)) m w ∧
      Transit.WholeData C w p₀ (Transit.replace (home C h) 0
        (fun i => evaluate (oriented rev (chainMatrix W J (xs.map Layer.piece))) (Y i))) := by
  obtain ⟨hi,hq,he,ha,hd,hz,hf⟩ := hr.startup.bounds
  have htop := hr.apart
  obtain ⟨v,hv,hk,hcv,hxv⟩ := prime_ok (push s p₀) rev h hr.startup hc hx
  have hyv := hy.retain (v:=v) (fun i hi _ => hk i (Or.inr (by omega)))
  obtain ⟨w,hw,hwk,hout⟩ := padded_ok s rev h hr hp (hp.stable hb hk hr.startup.full.cache)
    hcv hxv Y hyv
  refine ⟨w,Cmd.seq_ok hv hw,?_,hout⟩
  intro i hi'
  exact (hwk i (by omega)).trans (hk i (by omega))


end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

