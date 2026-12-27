import BSV2.AppendixScaleFactorySite

/-! Mainline packing in and out. The supplied site-major array is
disjoint from the temporary transposed image. -/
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

theorem run_site [Fact (1<b)] [NeZero L] (s : Mem) (neg rev : Bool)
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
    (hy : Groups (Radix.code C) m p₀ Y)
    (hgap : (board a G F (total I) U (2*n) k).stop (total I) U R+k*(U*total I)≤p₀)
    (hroom : p₀+k*(U*total I)≤2^RAM.wordBits m₀ (p+2)-1) :
    let w := board a G F (total I) U (2*n) k
    let J := chunk G D j
    let H := whole_hits (weights T neg) J (BSV2.ell m₀)
    let p' := w.stop (total I) U R
    let code := w.startRegs (push (push s p₀) p') P L G F (total I) U (2*n) k D j (BSV2.ell m₀) neg rev
    ∃ v, Cmd.Runs m code (2^RAM.wordBits m₀ (p+2)-1)
        (siteOverhead k (total I) U+(S₀/(BSV2.H m₀)^r+k*SparseCount.scan (denseCap U (BSV2.ell m₀) q α)
          (weights T neg) (BSV2.ell m₀) D j)) v (siteProgram b l P.driver) ∧
      (∀ i < w.ports.input, v i=m i) ∧
      Groups (Radix.code C) v p₀ (Transit.replace (home C H) Y
        (fun i => evaluate (oriented rev (W.expandMatrix (partialOp M Jᶜ))) (Y i))) := by
  let w := board a G F (total I) U (2*n) k
  let p' := w.stop (total I) U R
  let code := w.startRegs (push (push s p₀) p') P L G F (total I) U (2*n) k D j (BSV2.ell m₀) neg rev
  let B := 2^RAM.wordBits m₀ (p+2)-1
  have hgap' : p'+k*(U*total I)≤p₀ := hgap
  have hroom' : p₀+k*(U*total I)≤B := hroom
  have hfit : Planes.Space b L B := Grid.Clock.all_lanes hlarge.positive hb hL
  have hbound : (m₀+2)^(p+2)≤B :=
    Nat.le_sub_one_of_lt (word_fits _ (by omega : 0<p+2))
  have hc : k≤B := hk.trans ((Nat.pow_le_pow_right (by omega : 0<m₀+2)
    (by omega : p≤p+2)).trans hbound)
  have hn := hsmall.envelope.size
  have hu := hsmall.envelope.order
  have hs := hsmall.data.trans hlarge.S_le
  have hm' := Nat.le_self_pow (by omega : p+2≠0) (m₀+2)
  have hN : total I≤B := (Nat.le_mul_of_pos_left _ hu).trans (hs.trans (by omega))
  have hU : U≤B := (Nat.le_mul_of_pos_right _ hn).trans (hs.trans (by omega))
  have h₁ : p₀+k*(total I*U)≤B := by rwa [Nat.mul_comm (total I) U]
  have h₂ : p'+k*(total I*U)≤p₀ := by rwa [Nat.mul_comm (total I) U]
  obtain ⟨v,hv,hvk,hvy⟩ := Transit.from_site_ok code hfit hN hU hc h₁ (h₂.trans (by omega : p₀≤B))
    (Or.inr h₂) hy
  have ha₁ : Args m code B 10 [total I,U,p₀,p',k] [reg 14,reg 0,reg 33,reg 32,reg 11] :=
    .cons (slot_ok m 14 rfl hN) (.cons (slot_ok m 0 rfl hU)
      (.cons (slot_ok m 33 (x:=p₀) rfl (by omega)) (.cons (slot_ok m 32 (x:=p') rfl (by omega))
        (.cons (slot_ok m 11 rfl hc) .nil))))
  have hlow : w.mirror≤p' := (board_memory a G F (total I) U (2*n) k R).2.2
  have hbefore : w.ports.input≤w.mirror := Nat.le_add_right ..
  have hbase' : P.stop≤w.ports.input := hbase.trans (board_memory a G F (total I) U (2*n) k R).1
  have hready' := hp.stable hready hvk (hbase'.trans (hbefore.trans hlow))
  have hxv := hx.retain (v:=v) (fun i hi => hvk i (Or.inl (hi.trans_le hlow)))
  obtain ⟨z,hz,hzk,hout⟩ := run_generated (push s p₀) neg rev hsmall hlarge ha hk hr hb hL hl
    hunit hbase hcap hD hj hp hready' hpay hα hcost hxv hm Y hvy
  have ha₂ : Args z code B 10 [U,total I,p',p₀,k] [reg 0,reg 14,reg 32,reg 33,reg 11] :=
    .cons (slot_ok z 0 rfl hU) (.cons (slot_ok z 14 rfl hN)
      (.cons (slot_ok z 32 (x:=p') rfl (by omega)) (.cons (slot_ok z 33 (x:=p₀) rfl (by omega))
        (.cons (slot_ok z 11 rfl hc) .nil))))
  obtain ⟨y,hy',hyk,hend⟩ := Transit.to_site_ok code hfit hN hU hc
    (hgap'.trans (by omega : p₀≤B)) hroom' (Or.inl hgap') hout
  refine ⟨y,(Cmd.seq_ok (Cmd.call_ok ha₁ hv) (Cmd.seq_ok hz (Cmd.call_ok ha₂ hy'))).mono ?_,
    ?_,hend⟩
  · unfold Transit.exchangeTime siteOverhead
    rw [Nat.mul_comm (total I) U]
    ring_nf
    exact le_rfl
  · intro i hi
    have hi' : i<w.ports.input := hi
    have hip : i<p' := by omega
    rw [hyk _ (Or.inl (by omega)),hzk _ (Or.inl hi),hvk _ (Or.inl hip)]
    intro x
    exact ne_of_lt (hip.trans_le (Transit.dense_bounds _ _ x.1 x.2.1.val x.2.2).1)

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
