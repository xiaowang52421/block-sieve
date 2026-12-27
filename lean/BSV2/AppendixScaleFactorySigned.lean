import BSV2.AppendixScaleFactorySelect

/-! Signed selection is performed on the reference matching T. Each
installed shear has its own independent matching. -/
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

theorem select_ok {V : ℕ} (s : Mem) (q : Replay) (neg : Bool)
    (hr : SelectRoom P d B L l G F (total I) V U xs.length u z f R k t o g D j ell)
    (hx : Seed W C T d F a t m xs) :
    ∃ v, Cmd.Runs m (signedRegs s d q G F (total I) U xs.length a t o g D j ell neg)
        B (24+Grid.Clock.Mirror.scanTime G F (total I)) v select ∧
      Keeps t (d.inv-t) m v ∧ Source W C (whole_hits (weights T neg) (chunk G D j) ell) d v ∧
      Records W C d.raw F v xs := by
  let y := signedRegs s d q G F (total I) U xs.length a t o g D j ell neg
  obtain ⟨ht,ho,hg,hu,hz,hb⟩ := hr.lower
  have hbound : Grid.Score.cutAt g G (total I)≤B := by rw [← hr.cut];omega
  have hbuild := hr.core.full.map.ready.build
  obtain ⟨v,hv,hk,hm,hs⟩ := Grid.Clock.Mirror.scan_ok y neg (fun i => Pairing.trivial (I i))
    hx.rows hr.chunkSize hr.chunkIndex hbuild.size hbuild.stride le_rfl hr.alphabet
    hr.gates hr.ceiling hbound
  have args := select_args s q neg hr hx.rows
  have hf := hx.front
  rw [← hr.cut] at hk hs
  have hrec : Records W C d.raw F v xs :=
    (Records.promote (d:={d.raw with rank := t}) (hx.records.rank t) hr.entries
      (show t≤d.inv by omega) (v:=v) (fun i hi => hk i (Or.inl hi))).rank d.rank
  refine ⟨v,Cmd.call_ok args hv,hk,⟨?_,?_,?_,hx.polynomial.transfer hk (Or.inl hf),
    by omega⟩,hrec⟩
  · rw [hr.mask]
    exact hs
  · rw [hr.off]
    omega
  · rw [hr.off]
    exact hm.off

theorem signed_ok [Fact (1<b)] [NeZero L] (s : Mem) (neg rev : Bool)
    (hr : SelectRoom P d B L l G F (total I)
      (hits (weights T neg) (chunk G D j) ell).card U xs.length u z f R k t o g D j ell)
    (hp : P.Sound) (hb : P.ready m) (hx : Seed W C T d F a t m xs)
    (Y : Fin k → Address I × Fin U → V b L)
    (hy : let H := whole_hits (weights T neg) (chunk G D j) ell
          Groups (encoding (home C H)) m u (fun i => gather (home C H) (Y i))) :
    let J := chunk G D j
    let H := whole_hits (weights T neg) J ell
    let S := hits (weights T neg) J ell
    ∃ w, Cmd.Runs m (signedRegs s d (replay P L u z f rev k) G F (total I) U xs.length
        a t o g D j ell neg) B (signedTime P d F U Jᶜ S xs k) w (signedProgram b l P.driver) ∧
      Untouched t (z+footprint S.card U z f R) m w ∧
      Groups (encoding (home C H)) w u (fun i => gather (home C H)
        (evaluate (oriented rev (chainMatrix W Jᶜ (xs.map Layer.piece))) (Y i))) := by
  let H := whole_hits (weights T neg) (chunk G D j) ell
  obtain ⟨ht,ho,hg,hu,hz,hb'⟩ := hr.lower
  obtain ⟨v,hv,hk,hs,hrec⟩ := select_ok s (replay P L u z f rev k) neg hr hx
  have hyv := Groups.retain (v:=v) hy (fun j hj _ => hk j (Or.inr (by omega)))
  obtain ⟨w,hw,hwk,hout⟩ := boot_ok (frame s [a,t,o,g,D,j,ell,neg.toNat]) rev H
    hr.core hp (hp.stable hb hk hr.cache) hs hrec Y hyv
  refine ⟨w,Cmd.seq_ok hv hw,?_,hout⟩
  intro i hi
  exact (hwk i (by omega)).trans (hk i (by omega))

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
