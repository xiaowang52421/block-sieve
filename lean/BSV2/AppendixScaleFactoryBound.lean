import BSV2.AppendixScaleFactoryBoard

/-! A single charged execution from unsigned score rows, mixed raw
layers and compact data. The peak and setup majorant are independent
of the sign and of the selected set. -/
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
variable {A₀ q : ℕ} {α : ℝ}

def setup (b G N U n : ℕ) :=
  264+inverseTime U+N*(60+338*G)+n*buildCharge b G N U

theorem selector_charge (G : ℕ) (hN : 0<N) (hF : F≤N) :
    Grid.Clock.Mirror.scanTime G F N≤100+N*(20+338*G) := by
  have hg := Nat.mul_le_mul_left G (show 150+101*F≤251*N by omega)
  unfold Grid.Clock.Mirror.scanTime Grid.Clock.Mirror.time Grid.Clock.bookTime
    Grid.Score.selectTime Grid.Score.gateTime Grid.Score.hitTime
  nlinarith only [hg]

omit [CommRing E] in
theorem signed_charge (h : Whole J S) (hp : Bank.Paid P A₀ α) (hα : 0≤α)
    (hU : 0<U) (hN : 0<total I) (hF : F≤total I)
    (hcost : xs.length*adjustedRate b U A₀≤ell^q) :
    signedTime P d F U J S xs k ≤
      setup b G (total I) U xs.length+k*(36+denseCap U ell q α S.card J.card) := by
  have ht := full_charge (d:=d) (k:=k) h hp hα hU hN hF hcost
  have hs := selector_charge G hN hF
  unfold signedTime bootTime setup
  unfold setupCharge at ht
  nlinarith only [ht,hs]

def fixedLimit (a b L G F N U n k R ell : ℕ) :=
  2^(signedBits a b L G F N U n k R ell)-1

theorem run_signed [Fact (1<b)] [NeZero L] (s : Mem) (neg rev : Bool)
    (hN : 0<total I) (hF : F≤total I) (hU : 0<U)
    (hl : l=2 ∨ l=3) (hunit : IsUnit (l:ZMod b)) (hbase : P.stop≤a)
    (hcap : Grid.Clock.capacity P (total I) R) (hD : 0<D) (hj : j<G/D)
    (hp : P.Sound) (hready : P.ready m)
    (hpay : Bank.Paid P A₀ α) (hα : 0≤α) (hcost : xs.length*adjustedRate b U A₀≤ell^q)
    (hx : let w := board a G F (total I) U xs.length k
          Seed W C T w.ports F w.reference w.mirror m xs)
    (Y : Fin k → Address I × Fin U → V b L)
    (hy : let w := board a G F (total I) U xs.length k
          let H := whole_hits (weights T neg) (chunk G D j) ell
          Groups (encoding (home C H)) m w.data (fun i => gather (home C H) (Y i))) :
    let w := board a G F (total I) U xs.length k
    let J := chunk G D j
    let H := whole_hits (weights T neg) J ell
    let S := hits (weights T neg) J ell
    ∃ v, Cmd.Runs m (w.startRegs s P L G F (total I) U xs.length k D j ell neg rev)
        (fixedLimit a b L G F (total I) U xs.length k R ell)
        (setup b G (total I) U xs.length+k*(36+denseCap U ell q α S.card Jᶜ.card))
        v (signedProgram b l P.driver) ∧
      Untouched w.mirror (w.stop (total I) U R) m v ∧
      Groups (encoding (home C H)) v w.data (fun i => gather (home C H)
        (evaluate (oriented rev (chainMatrix W Jᶜ (xs.map Layer.piece))) (Y i))) := by
  let w := board a G F (total I) U xs.length k
  let J := chunk G D j
  let S := hits (weights T neg) J ell
  have hV : S.card≤total I := card_le_univ _
  have hr := board_room hN hV hU hl hunit hbase hcap hD hj
    (signed_bits a b L G F (total I) U xs.length k R ell)
  obtain ⟨v,hv,hk,hout⟩ := signed_ok s neg rev hr hp hready hx Y hy
  have htime := signed_charge (d:=w.ports) (k:=k) (whole_hits (weights T neg) J ell)
    hpay hα hU hN hF hcost
  have hstop := (board_frame (a:=a) (G:=G) (F:=F) (n:=xs.length) (U:=U) (k:=k) (R:=R) hV).2.2.2
  refine ⟨v,hv.mono htime,?_,hout⟩
  intro i hi
  exact hk i (hi.imp_right (fun h => hstop.trans h))

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
