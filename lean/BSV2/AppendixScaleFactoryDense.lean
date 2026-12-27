import BSV2.AppendixScaleFactoryRouted

/-! A dense in-place launch shares the original selection frame.
The final operand is the external array base above the temporary region. -/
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

def pumpArgs := [reg 0,reg 1,reg 2,reg 3,reg 4,reg 5,reg 6,reg 7,reg 8,reg 9,reg 10,reg 11,
  reg 12,reg 13,reg 14,reg 15,reg 16,reg 17,reg 18,reg 19,reg 20,reg 21,reg 22,reg 23,reg 32]

def denseProgram (b l : ℕ) (driver : Bank.Driver) :=
  Cmd.seq select (.call pumpArgs (pump b l driver))

omit [∀ i, DecidableEq (I i)] in
theorem pump_args [NeZero b] {V : ℕ} (s : Mem) (neg rev : Bool)
    (hr : SelectRoom P d B L l G F (total I) V U xs.length u z f R k t o g D j ell)
    (hp : P.Sound) (hx : Seed W C T d F a t m xs) (hp₀ : p₀≤B) :
    Args v (signedRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U xs.length
        a t o g D j ell neg) B 50
      [U,L,d.inv,d.front,P.base,d.directory,xs.length,u,z,f,rev.toNat,k,G,F,total I,
        d.radix,d.gate,d.rank,d.mask,d.input,d.tables,width G F U,
        offset G F (total I) U,Grid.reserved (total I),p₀] pumpArgs := by
  let y := signedRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U xs.length
    a t o g D j ell neg
  obtain ⟨ht,ho,hg,hu,hz,hb⟩ := hr.lower
  obtain ⟨hi,hq,he,ha,hd,hz',hf⟩ := hr.core.bounds
  have hB := hr.core.full.map.ready.batch.fit.threshold
  have hp' := hp.header.trans hr.cache
  have hfront := hx.front
  have hrad := hx.rows.arities.room
  have hgate := hr.off
  have hmask := hr.mask
  have hraw := hr.entries
  have hroom := hr.core.pitchBound
  unfold Grid.Score.maskAt at hmask
  unfold Ports.record at hraw
  unfold pitch at hroom
  have aᵣ (i y' : ℕ) (he : y i=y') (hy : y'≤B) := slot_ok v i (s:=y) he hy
  exact .cons (aᵣ 0 U rfl (by omega)) (.cons (aᵣ 1 L rfl hr.core.full.map.ready.batch.fit.space.lanes)
    (.cons (aᵣ 2 d.inv rfl (by omega)) (.cons (aᵣ 3 d.front rfl (by omega))
    (.cons (aᵣ 4 P.base rfl (by omega)) (.cons (aᵣ 5 d.directory rfl (by omega))
    (.cons (aᵣ 6 xs.length rfl (by omega)) (.cons (aᵣ 7 u rfl (by omega))
    (.cons (aᵣ 8 z rfl (by omega)) (.cons (aᵣ 9 f rfl (by omega))
    (.cons (aᵣ 10 rev.toNat rfl (rev.toNat_le.trans (by omega))) (.cons (aᵣ 11 k rfl hr.core.full.map.ready.batch.count)
    (.cons (aᵣ 12 G rfl (by omega)) (.cons (aᵣ 13 F rfl hr.core.full.map.ready.build.stride)
    (.cons (aᵣ 14 (total I) rfl hr.core.full.map.ready.build.full) (.cons (aᵣ 15 d.radix rfl (by omega))
    (.cons (aᵣ 16 d.gate rfl (by omega)) (.cons (aᵣ 17 d.rank rfl (by omega))
    (.cons (aᵣ 18 d.mask rfl (by omega)) (.cons (aᵣ 19 d.input rfl (by omega))
    (.cons (aᵣ 20 d.tables rfl (by omega)) (.cons (aᵣ 21 (width G F U) rfl hr.core.widthBound)
    (.cons (aᵣ 22 (offset G F (total I) U) rfl (by omega)) (.cons (aᵣ 23 (Grid.reserved (total I)) rfl (by omega))
    (.cons (aᵣ 32 p₀ rfl (by omega)) .nil))))))))))))))))))))))))

noncomputable def denseTime (P : Bank.Plan b) (d : Ports) (F U : ℕ)
    (J : Finset (Fin G)) (S : Finset (Address I)) (xs : List (Layer I E)) (k : ℕ) :=
  signedTime P d F U J S xs k+50+2*routeTime k S.card U

theorem dense_ok [Fact (1<b)] [NeZero L] (s : Mem) (neg rev : Bool)
    (hr : SelectRoom P d B L l G F (total I)
      (hits (weights T neg) (chunk G D j) ell).card U xs.length u z f R k t o g D j ell)
    (hsep : z+footprint (hits (weights T neg) (chunk G D j) ell).card U z f R≤p₀)
    (harr : p₀+k*(U*total I)≤B)
    (hp : P.Sound) (hb : P.ready m) (hx : Seed W C T d F a t m xs)
    (Y : Fin k → Address I × Fin U → V b L) (hy : Transit.WholeData C m p₀ Y) :
    let J := chunk G D j
    let H := whole_hits (weights T neg) J ell
    let S := hits (weights T neg) J ell
    ∃ w, Cmd.Runs m (signedRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U
        xs.length a t o g D j ell neg) B (denseTime P d F U Jᶜ S xs k) w
          (denseProgram b l P.driver) ∧
      Preserves (home C H) t p₀ k U m w ∧
      Transit.WholeData C w p₀ (Transit.replace (home C H) Y
        (fun i => evaluate (oriented rev (chainMatrix W Jᶜ (xs.map Layer.piece))) (Y i))) := by
  let H := whole_hits (weights T neg) (chunk G D j) ell
  let y := signedRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U xs.length
    a t o g D j ell neg
  obtain ⟨ht,ho,hg,hu,hz,hb'⟩ := hr.lower
  obtain ⟨v,hv,hk,hs,hrec⟩ := select_ok (push s p₀) (replay P L u z f rev k) neg hr hx
  have hyv := hy.retain (v:=v) (fun i hi _ => hk i (Or.inr (by omega)))
  have args := pump_args (v:=v) s neg rev hr hp hx (show p₀≤B by omega)
  obtain ⟨w,hw,hwk,hout⟩ := pump_ok y rev H ⟨hr.core,hsep,harr⟩ hp
    (hp.stable hb hk hr.cache) hs hrec Y hyv
  refine ⟨w,(Cmd.seq_ok hv (Cmd.call_ok args hw)).mono ?_,?_,hout⟩
  · unfold denseTime signedTime bootTime fullTime mappedTime primeTime routedTime
    omega
  · intro i hi hn
    exact (hwk i (by omega) hn).trans (hk i (by omega))

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
