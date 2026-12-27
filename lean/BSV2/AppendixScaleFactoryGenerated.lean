import BSV2.AppendixScaleFactoryBare

/-! End-to-end installation and execution from the live tick query
fields. Charge type generation to the same setup allowance. -/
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

theorem tag_charge (hs : Small b G F N U (2*n) X m₀ S₀ (r+1))
    (hl : Bank.Large m₀ S₀) :
    tagTime n+S₀/(BSV2.H m₀)^(r+1)≤S₀/(BSV2.H m₀)^r := by
  have ht : tagTime n≤setup b G N U (2*n)+116 := by
    have h := Nat.mul_le_mul_left (2*n) (show 580≤buildCharge b G N U by
      unfold buildCharge;omega)
    unfold setup tagTime
    omega
  have he := (Nat.mul_le_mul_right _ ht).trans hs.cheap
  have hp := Nat.pow_pos (n:=r) (Cost.H_pos m₀)
  have hr := Nat.div_mul_le_self S₀ ((BSV2.H m₀)^(r+1))
  have hle := (Nat.le_div_iff_mul_le (Nat.pow_pos (n:=r+1) (Cost.H_pos m₀))).mpr he
  apply (Nat.le_div_iff_mul_le hp).mpr
  apply le_trans _ hr
  have hmul := Nat.mul_le_mul_left (S₀/(BSV2.H m₀)^(r+1))
    (show 2≤BSV2.H m₀ by have := hl.height;omega)
  calc
    _ ≤ (S₀/(BSV2.H m₀)^(r+1)*BSV2.H m₀)*(BSV2.H m₀)^r := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [Nat.mul_assoc,← pow_succ']

theorem run_generated [Fact (1<b)] [NeZero L] (s : Mem) (neg rev : Bool)
    (hsmall : Small b G F (total I) U (2*n) X m₀ S₀ (r+1))
    (hlarge : Bank.Large m₀ S₀) (ha : a≤(m₀+2)^p) (hk : k≤(m₀+2)^p)
    (hr : R≤S₀) (hb : b≤p+2) (hL : L≤Boundary.lanes b (BSV2.H m₀))
    (hl : l=2 ∨ l=3) (hunit : IsUnit (l:ZMod b)) (hbase : P.stop≤a)
    (hcap : Grid.Clock.capacity P (total I) R) (hD : 0<D) (hj : j<G/D)
    (hp : P.Sound) (hready : P.ready m)
    (hpay : Bank.Paid P A₀ α) (hα : 0≤α)
    (hcost : max 112 ((2*n)*adjustedRate b U A₀)≤(BSV2.ell m₀)^q)
    (hx : BareSeed W C T A (board a G F (total I) U (2*n) k) F n m)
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
          (weights T neg) (BSV2.ell m₀) D j) v (generated b l P.driver) ∧
      Preserves (home C H) w.ports.input p' k U m v ∧
      Transit.WholeData C v p' (Transit.replace (home C H) Y
        (fun i => evaluate (oriented rev (W.expandMatrix (partialOp M Jᶜ))) (Y i))) := by
  let w := board a G F (total I) U (2*n) k
  let p' := w.stop (total I) U R
  let code := w.startRegs (push s p') P L G F (total I) U (2*n) k D j (BSV2.ell m₀) neg rev
  let B := 2^RAM.wordBits m₀ (p+2)-1
  have hw := hsmall.word hlarge ha hk hr hb hL
  have htop : p'+k*(U*total I)≤B := (max_le_iff.mp hw).2
  have hlower : 2≤B := by
    have ht : 2^32 ≤ B := by
      exact (le_max_left ..).trans ((le_max_right ..).trans ((le_max_left ..).trans
        ((le_max_left ..).trans (max_le_iff.mp hw).1)))
    omega
  obtain ⟨hstart,hlen,hstop⟩ := board_memory a G F (total I) U (2*n) k R
  have he : w.ports.record G F U (2*n)≤B := hstop.trans ((Nat.le_add_right _ _).trans htop)
  obtain ⟨v,hv,htags⟩ := tag_ok m code rfl rfl rfl he hlower
  have keep := htags.keeps
  have hp' : P.stop≤w.ports.input := hbase.trans hstart
  have hmem : w.ports.input+2*n*width G F U≤p' := hstop
  have hy' : Transit.WholeData C v p' Y :=
    Transit.WholeData.retain hy (fun i hi _ => keep i (Or.inr (hmem.trans hi)))
  obtain ⟨y,hy',hyk,hout⟩ := run_ticks s neg rev hsmall hlarge ha hk hr hb hL hl hunit hbase
    hcap hD hj hp (hp.stable hready keep hp') hpay hα hcost (hx.tagged htags) hm Y hy'
  refine ⟨y,(Cmd.seq_ok hv hy').mono ?_,?_,hout⟩
  · have := tag_charge hsmall hlarge
    omega
  · intro i hi hn
    have hlow : w.ports.input≤w.mirror := Nat.le_add_right ..
    exact (hyk i (hi.imp_left (fun h => h.trans_le hlow)) hn).trans
      (keep i (hi.imp_right (fun h => hmem.trans h)))

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
