import BSV2.AppendixScaleFactoryQueries

/-! Execute the exact matrices implemented by a supplied family of
ticks. No uncharged choice of a layer list or rank map is needed. -/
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
variable {A : ∀ i, ℕ → Sync.Tick E (I i)} {M : Tensor.Family I E}
variable {A₀ q X m₀ S₀ r : ℕ} {α : ℝ}

theorem run_ticks [Fact (1<b)] [NeZero L] (s : Mem) (neg rev : Bool)
    (hsmall : Small b G F (total I) U (2*n) X m₀ S₀ r)
    (hlarge : Bank.Large m₀ S₀) (ha : a≤(m₀+2)^p) (hk : k≤(m₀+2)^p)
    (hr : R≤S₀) (hb : b≤p+2) (hL : L≤Boundary.lanes b (BSV2.H m₀))
    (hl : l=2 ∨ l=3) (hunit : IsUnit (l:ZMod b)) (hbase : P.stop≤a)
    (hcap : Grid.Clock.capacity P (total I) R) (hD : 0<D) (hj : j<G/D)
    (hp : P.Sound) (hready : P.ready m)
    (hpay : Bank.Paid P A₀ α) (hα : 0≤α)
    (hcost : max 112 ((2*n)*adjustedRate b U A₀)≤(BSV2.ell m₀)^q)
    (hx : TickSeed W C T A (board a G F (total I) U (2*n) k) F n m)
    (hm : ∀ i, Sync.run (A i) n=(M i).mulVec)
    (Y : Fin k → Address I × Fin U → V b L)
    (hy : let w := board a G F (total I) U (2*n) k
          Transit.WholeData C m (w.stop (total I) U R) Y) :
    let w := board a G F (total I) U (2*n) k
    let J := chunk G D j
    let H := whole_hits (weights T neg) J (BSV2.ell m₀)
    let p' := w.stop (total I) U R
    let code := w.startRegs (push s p') P L G F (total I) U (2*n) k D j (BSV2.ell m₀) neg rev
    ∃ v, Cmd.Runs m code (2^RAM.wordBits m₀ (p+2)-1)
        (S₀/(BSV2.H m₀)^r+k*SparseCount.scan (denseCap U (BSV2.ell m₀) q α)
          (weights T neg) (BSV2.ell m₀) D j) v (denseProgram b l P.driver) ∧
      Preserves (home C H) w.mirror p' k U m v ∧
      Transit.WholeData C v p' (Transit.replace (home C H) Y
        (fun i => evaluate (oriented rev (W.expandMatrix (partialOp M Jᶜ))) (Y i))) := by
  have hs : Small b G F (total I) U (layers A n).length X m₀ S₀ r := by
    rwa [layers_length]
  have hc : max 112 ((layers A n).length*adjustedRate b U A₀)≤(BSV2.ell m₀)^q := by
    rwa [layers_length]
  have hi : let w := board a G F (total I) U (layers A n).length k
            Seed W C T w.ports F w.reference w.mirror m (layers A n) := by
    rw [layers_length]
    exact hx.seed
  have hd : let w := board a G F (total I) U (layers A n).length k
            Transit.WholeData C m (w.stop (total I) U R) Y := by
    rwa [layers_length]
  have run := run_word s neg rev hs hlarge ha hk hr hb hL hl hunit hbase hcap hD hj
    hp hready hpay hα hc hi Y hd
  simpa only [layers_length,layers_matrix W _ hm] using run

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
