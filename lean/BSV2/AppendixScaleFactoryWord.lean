import BSV2.AppendixScaleFactoryCheap

/-! Charge all live traffic to the existing scan envelope. The first
summand budgets the two transfers and launch overhead. The smaller second
summand budgets the dense transform on exactly the selected sites. -/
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
variable {A₀ q X m₀ S₀ r : ℕ} {α : ℝ}

theorem transfer_cap {V : ℕ} (hU : 0<U) (hN : 0<N) (hV : V≤N)
    (hα : 0≤α) (he : 112≤ell^q) :
    36+76*(V*U)≤denseCap U ell q α N D := by
  have hn := Nat.mul_pos hU hN
  have hv := Nat.mul_le_mul_right U hV
  have ht : 36+76*(V*U)≤ell^q*U*N := by
    have hh := Nat.mul_le_mul_right (U*N) he
    nlinarith only [hh,hn,hv]
  apply Nat.le_floor
  apply le_trans _ (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (by simp) hα))
  exact_mod_cast ht

omit [∀ i, DecidableEq (I i)] in
theorem scan_cap (w : ∀ i, I i → ℤ) (hU : 0<U) (hN : 0<total I)
    (hα : 0≤α) (he : 112≤ell^q) (hD : 0<D) (hj : j<G/D) :
    let J := chunk G D j
    let V := (hits w J ell).card
    36+76*(V*U)+denseCap U ell q α V Jᶜ.card ≤
      SparseCount.scan (denseCap U ell q α) w ell D j := by
  dsimp only
  have hv : (hits w (chunk G D j) ell).card≤total I := card_le_univ _
  rw [card_compl,Fintype.card_fin,chunk_card hD hj]
  exact Nat.add_le_add_right (transfer_cap hU hN hv hα he) _

theorem run_word [Fact (1<b)] [NeZero L] (s : Mem) (neg rev : Bool)
    (hsmall : Small b G F (total I) U xs.length X m₀ S₀ r)
    (hlarge : Bank.Large m₀ S₀) (ha : a≤(m₀+2)^p) (hk : k≤(m₀+2)^p)
    (hr : R≤S₀) (hb : b≤p+2) (hL : L≤Boundary.lanes b (BSV2.H m₀))
    (hl : l=2 ∨ l=3) (hunit : IsUnit (l:ZMod b)) (hbase : P.stop≤a)
    (hcap : Grid.Clock.capacity P (total I) R) (hD : 0<D) (hj : j<G/D)
    (hp : P.Sound) (hready : P.ready m)
    (hpay : Bank.Paid P A₀ α) (hα : 0≤α)
    (hcost : max 112 (xs.length*adjustedRate b U A₀)≤(BSV2.ell m₀)^q)
    (hx : let w := board a G F (total I) U xs.length k
          Seed W C T w.ports F w.reference w.mirror m xs)
    (Y : Fin k → Address I × Fin U → V b L)
    (hy : let w := board a G F (total I) U xs.length k
          Transit.WholeData C m (w.stop (total I) U R) Y) :
    let w := board a G F (total I) U xs.length k
    let J := chunk G D j
    let H := whole_hits (weights T neg) J (BSV2.ell m₀)
    let p' := w.stop (total I) U R
    let code := w.startRegs (push s p') P L G F (total I) U xs.length k D j (BSV2.ell m₀) neg rev
    ∃ v, Cmd.Runs m code (2^RAM.wordBits m₀ (p+2)-1)
        (S₀/(BSV2.H m₀)^r+k*SparseCount.scan (denseCap U (BSV2.ell m₀) q α)
          (weights T neg) (BSV2.ell m₀) D j) v (denseProgram b l P.driver) ∧
      Preserves (home C H) w.mirror p' k U m v ∧
      Transit.WholeData C v p' (Transit.replace (home C H) Y
        (fun i => evaluate (oriented rev (chainMatrix W Jᶜ (xs.map Layer.piece))) (Y i))) := by
  have env := hsmall.envelope
  obtain ⟨hc,hh⟩ := max_le_iff.mp hcost
  have hw := hsmall.word hlarge ha hk hr hb hL
  have hlimit : 2^(denseBits a b L G F (total I) U xs.length k R (BSV2.ell m₀))-1 ≤
      2^RAM.wordBits m₀ (p+2)-1 := by
    refine Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) ?_) _
    unfold denseBits
    apply Nat.succ_le_of_lt
    apply (Nat.log_lt_iff_lt_pow (by decide : 1<2) ?_).mpr
    · have hp' := Nat.pow_pos (n:=RAM.wordBits m₀ (p+2)) (by decide : 0<2)
      omega
    · unfold denseNeed signedNeed arithmetic
      exact ne_of_gt (lt_of_lt_of_le (by decide : 0<2^32)
        ((le_max_left ..).trans ((le_max_right ..).trans ((le_max_left ..).trans
          ((le_max_left ..).trans (le_max_left ..))))))
  have ht := scan_cap (weights T neg) env.order env.size hα hc hD hj
  have hs := (Nat.le_div_iff_mul_le (Nat.pow_pos (Cost.H_pos m₀))).mpr hsmall.cheap
  obtain ⟨v,hv,hk',ho⟩ := run_dense s neg rev env.size env.stride env.order hl hunit hbase
    hcap hD hj hp hready hpay hα hh hx Y hy
  exact ⟨v,⟨hv.1,hv.2.1.trans (Nat.add_le_add hs (Nat.mul_le_mul_left k ht)),
    hv.2.2.1.trans hlimit,hv.2.2.2⟩,hk',ho⟩

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
