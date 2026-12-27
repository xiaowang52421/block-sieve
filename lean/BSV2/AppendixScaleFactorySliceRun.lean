import BSV2.AppendixScaleFactoryAxisMask

/-! Common implementation of a full-grid portion and a selected portion. -/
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

namespace Slice
variable (mode : Slice)

theorem choose_ok {V : ℕ} (s : Mem) (q : Replay) (neg : Bool)
    (hr : SelectRoom P d B L l G F (total I) V U xs.length u z f R k t o g D j ell)
    (hx : Seed W C T d F a t m xs) :
    ∃ v, Cmd.Runs m (signedRegs s d q G F (total I) U xs.length a t o g D j ell neg)
        B (24+Grid.Clock.Mirror.scanTime G F (total I)) v mode.selectCode ∧
      Keeps t (d.inv-t) m v ∧
      Source W C (mode.closed (weights T neg) (chunk G D j) ell) d v ∧
      Records W C d.raw F v xs := by
  cases mode with
  | entire flip => exact allMask_ok s q neg flip hr hx
  | restricted => exact select_ok s q neg hr hx

def run (b l : ℕ) (driver : Bank.Driver) :=
  Cmd.seq mode.selectCode (.call pumpArgs (paddedPump b l driver))

noncomputable def value (J : Finset (Fin G))
    (w : ∀ i, I i → ℤ) (ell : ℕ) (rev : Bool) (M : Matrix (Address I × Fin U)
      (Address I × Fin U) (ZMod b)) (Y : Fin k → Address I × Fin U → V b L) :=
  fun i (x : Address I × Fin U) => if x.1 ∈ mode.sites w J ell then evaluate (oriented rev M) (Y i) x else 0

theorem run_ok [Fact (1<b)] [NeZero L] (s : Mem) (neg rev : Bool)
    (hr : SelectRoom P d B L l G F (total I)
      (mode.sites (weights T neg) (chunk G D j) ell).card U xs.length u z f R k t o g D j ell)
    (hsep : z+footprint (mode.sites (weights T neg) (chunk G D j) ell).card U z f R≤p₀)
    (harr : p₀+k*(U*total I)≤B)
    (hp : P.Sound) (hb : P.ready m) (hx : Seed W C T d F a t m xs)
    (Y : Fin k → Address I × Fin U → V b L) (hy : Transit.WholeData C m p₀ Y) :
    let J := chunk G D j
    let S := mode.sites (weights T neg) J ell
    ∃ v, Cmd.Runs m (signedRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U
        xs.length a t o g D j ell neg) B
        (denseTime P d F U (mode.axes J) S xs k+blankTime (total I) U k)
        v (mode.run b l P.driver) ∧
      Untouched t (p₀+k*(U*total I)) m v ∧
      Transit.WholeData C v p₀ (mode.value J (weights T neg) ell rev
        (chainMatrix W (mode.axes J) (xs.map Layer.piece)) Y) := by
  let H := mode.closed (weights T neg) (chunk G D j) ell
  let y := signedRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U
    xs.length a t o g D j ell neg
  obtain ⟨ht,ho,hg,hu,hz,hb'⟩ := hr.lower
  obtain ⟨v,hv,hk,hs,hrec⟩ := mode.choose_ok (push s p₀) (replay P L u z f rev k) neg hr hx
  have hyv := hy.retain (v:=v) (fun i hi _ => hk i (Or.inr (by omega)))
  have args := pump_args (v:=v) s neg rev hr hp hx (show p₀≤B by omega)
  obtain ⟨w,hw,hwk,hout⟩ := paddedPump_ok y rev H ⟨hr.core,hsep,harr⟩ hp
    (hp.stable hb hk hr.cache) hs hrec Y hyv
  refine ⟨w,(Cmd.seq_ok hv (Cmd.call_ok args hw)).mono ?_,?_,hout⟩
  · unfold denseTime signedTime bootTime fullTime mappedTime primeTime routedTime
    omega
  · intro i hi
    exact (hwk i (by omega)).trans (hk i (by omega))

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

