import BSV2.AppendixScaleFactoryDense

/-! In-place selected chain on a full physical array. No hot loop
touches unselected data. Both transfers are billed by selected volume. -/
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
variable {A₀ q : ℕ} {α : ℝ}

def denseNeed (a b L G F N U n k R ell : ℕ) :=
  max (signedNeed a b L G F N U n k R ell) ((board a G F N U n k).stop N U R+k*(U*N))
def denseBits (a b L G F N U n k R ell : ℕ) :=
  Nat.log 2 (denseNeed a b L G F N U n k R ell)+1

theorem dense_bits (a b L G F N U n k R ell : ℕ) :
    denseNeed a b L G F N U n k R ell ≤ 2^(denseBits a b L G F N U n k R ell)-1 :=
  Nat.le_sub_one_of_lt (Nat.lt_pow_succ_log_self (by decide) _)

omit [CommRing E] in
theorem dense_charge (h : Whole J S) (hp : Bank.Paid P A₀ α) (hα : 0≤α)
    (hU : 0<U) (hN : 0<total I) (hF : F≤total I)
    (hcost : xs.length*adjustedRate b U A₀≤ell^q) :
    denseTime P d F U J S xs k ≤ setup b G (total I) U xs.length+116+
      k*(36+76*(S.card*U)+denseCap U ell q α S.card J.card) := by
  have ht := signed_charge (d:=d) (k:=k) h hp hα hU hN hF hcost
  unfold denseTime routeTime Transit.moveTime
  nlinarith only [ht]

theorem run_dense [Fact (1<b)] [NeZero L] (s : Mem) (neg rev : Bool)
    (hN : 0<total I) (hF : F≤total I) (hU : 0<U)
    (hl : l=2 ∨ l=3) (hunit : IsUnit (l:ZMod b)) (hbase : P.stop≤a)
    (hcap : Grid.Clock.capacity P (total I) R) (hD : 0<D) (hj : j<G/D)
    (hp : P.Sound) (hready : P.ready m)
    (hpay : Bank.Paid P A₀ α) (hα : 0≤α) (hcost : xs.length*adjustedRate b U A₀≤ell^q)
    (hx : let w := board a G F (total I) U xs.length k
          Seed W C T w.ports F w.reference w.mirror m xs)
    (Y : Fin k → Address I × Fin U → V b L)
    (hy : let w := board a G F (total I) U xs.length k
          Transit.WholeData C m (w.stop (total I) U R) Y) :
    let w := board a G F (total I) U xs.length k
    let J := chunk G D j
    let H := whole_hits (weights T neg) J ell
    let S := hits (weights T neg) J ell
    let p := w.stop (total I) U R
    ∃ v, Cmd.Runs m (w.startRegs (push s p) P L G F (total I) U xs.length k D j ell neg rev)
        (2^(denseBits a b L G F (total I) U xs.length k R ell)-1)
        (setup b G (total I) U xs.length+116+
          k*(36+76*(S.card*U)+denseCap U ell q α S.card Jᶜ.card))
        v (denseProgram b l P.driver) ∧
      Preserves (home C H) w.mirror p k U m v ∧
      Transit.WholeData C v p (Transit.replace (home C H) Y
        (fun i => evaluate (oriented rev (chainMatrix W Jᶜ (xs.map Layer.piece))) (Y i))) := by
  let w := board a G F (total I) U xs.length k
  let J := chunk G D j
  let S := hits (weights T neg) J ell
  have hV : S.card≤total I := card_le_univ _
  have hb := dense_bits a b L G F (total I) U xs.length k R ell
  unfold denseNeed at hb
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hb
  have hr := board_room hN hV hU hl hunit hbase hcap hD hj h₁
  have hstop := (board_frame (a:=a) (G:=G) (F:=F) (n:=xs.length) (U:=U) (k:=k) (R:=R) hV).2.2.2
  obtain ⟨v,hv,hk,hout⟩ := dense_ok s neg rev hr hstop h₂ hp hready hx Y hy
  have htime := dense_charge (d:=w.ports) (k:=k) (whole_hits (weights T neg) J ell)
    hpay hα hU hN hF hcost
  exact ⟨v,hv.mono htime,hk,hout⟩

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
