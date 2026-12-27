import BSV2.AppendixScaleFactorySliceTags

/-! One pair of full-array layout exchanges per encoded input. The
two tensor portions run between these exchanges in the common buffer. -/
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
variable {A : ∀ i, ℕ → Sync.Tick E (I i)} {M : Tensor.Family I E}
variable {A₀ q : ℕ} {α : ℝ}
namespace Slice
namespace Mode
variable (op : Mode)

def site (b l : ℕ) (driver : Bank.Driver) := Cmd.seq
  (.call [reg 14,reg 0,reg 34,reg 32,reg 11] Transit.exchange)
  (.seq (op.tagged b l driver) (.call [reg 0,reg 14,reg 32,reg 34,reg 11] Transit.exchange))

def siteRegs (s : Mem) (P : Bank.Plan b) (a L G F N U n k R D j ell p₀ : ℕ)
    (neg adj rev : Bool) :=
  start (push (push s p₀) adj.toNat) P a L G F N U n k R D j ell neg (direction adj rev)

theorem site_ok [Fact (1<b)] [NeZero L] (s : Mem) (neg adj rev : Bool)
    (h : Bounds P B L l a G F (total I) U n k R D j ell)
    (hb : P.ready m)
    (hx : BareSeed W C T A (board a G F (total I) U (2*n) k) F n m)
    (hm : ∀ i, Sync.run (A i) n=(M i).mulVec)
    (Y : Batch I b U k L) (hy : Groups (Radix.code C) m p₀ Y)
    (hgap : buf a G F (total I) U n k R+k*(U*total I)≤p₀)
    (hroom : p₀+k*(U*total I)≤B) :
    let w := board a G F (total I) U (2*n) k
    let frame₀ := siteRegs s P a L G F (total I) U n k R D j ell p₀ neg adj rev
    ∃ v, Cmd.Runs m frame₀ B
        (siteOverhead k (total I) U+tagTime n+op.measured P A (weights T neg) a F U n k D j ell)
        v (op.site b l P.driver) ∧
      Untouched w.ports.input (p₀+k*(U*total I)) m v ∧
      Resident P W C T A w F n v ∧
      Groups (Radix.code C) v p₀ (op.apply W M (weights T neg) (chunk G D j) ell adj rev Y) := by
  let w := board a G F (total I) U (2*n) k
  let p' := buf a G F (total I) U n k R
  let frame₀ := siteRegs s P a L G F (total I) U n k R D j ell p₀ neg adj rev
  obtain ⟨hfit,hN,hU,hk,htop⟩ := h.frame
  have h₁ : p₀+k*(total I*U)≤B := by rwa [Nat.mul_comm (total I) U]
  have h₂ : p'+k*(total I*U)≤p₀ := by rw [Nat.mul_comm (total I) U];exact hgap
  have h₃ : p'+k*(U*total I)≤p₀ := hgap
  obtain ⟨v,hv,hvk,hvy⟩ := Transit.from_site_ok frame₀ hfit hN hU hk h₁
    (h₂.trans (by omega : p₀≤B)) (Or.inr h₂) hy
  have ha₁ : Args m frame₀ B 10 [total I,U,p₀,p',k] [reg 14,reg 0,reg 34,reg 32,reg 11] :=
    .cons (slot_ok m 14 rfl hN) (.cons (slot_ok m 0 rfl hU)
      (.cons (slot_ok m 34 (x:=p₀) rfl (by omega)) (.cons (slot_ok m 32 (x:=p') rfl (by omega))
        (.cons (slot_ok m 11 rfl hk) .nil))))
  have hlow : w.mirror≤p' := (board_memory a G F (total I) U (2*n) k R).2.2
  have hbefore : w.ports.input≤w.mirror := Nat.le_add_right ..
  have hbase : P.stop≤w.ports.input := h.base.trans (board_memory a G F (total I) U (2*n) k R).1
  have hready := h.sound.stable hb hvk (hbase.trans (hbefore.trans hlow))
  have hxv := hx.retain (v:=v) (fun i hi => hvk i (Or.inl (hi.trans_le hlow)))
  obtain ⟨z,hz,hzk,hzr,hout⟩ := op.tagged_ok (push s p₀) neg adj rev h hready hxv hm Y hvy
  have ha₂ : Args z frame₀ B 10 [U,total I,p',p₀,k] [reg 0,reg 14,reg 32,reg 34,reg 11] :=
    .cons (slot_ok z 0 rfl hU) (.cons (slot_ok z 14 rfl hN)
      (.cons (slot_ok z 32 (x:=p') rfl (by omega)) (.cons (slot_ok z 34 (x:=p₀) rfl (by omega))
        (.cons (slot_ok z 11 rfl hk) .nil))))
  obtain ⟨y,hy',hyk,hend⟩ := Transit.to_site_ok frame₀ hfit hN hU hk htop hroom (Or.inl hgap) hout
  have hyk' : Untouched w.mirror (p₀+k*(U*total I)) z y :=
    fun i hi => hyk i (hi.imp_left (fun hj => hj.trans_le (by omega)))
  refine ⟨y,(Cmd.seq_ok (Cmd.call_ok ha₁ hv) (Cmd.seq_ok hz (Cmd.call_ok ha₂ hy'))).mono ?_,
    ?_,hzr.retain h.sound h.base hyk',hend⟩
  · unfold Transit.exchangeTime siteOverhead
    rw [Nat.mul_comm (total I) U]
    ring_nf
    exact le_rfl
  · intro i hi
    have hv₀ : v i=m i := hvk i (hi.imp (fun hj => hj.trans_le (hbefore.trans hlow))
      (fun hj => h₂.trans ((Nat.le_add_right ..).trans hj)))
    have hz₀ : z i=v i := hzk i (hi.imp_right (fun hj => h₃.trans ((Nat.le_add_right ..).trans hj)))
    exact (hyk' i (hi.imp_left (fun hj => hj.trans_le hbefore))).trans (hz₀.trans hv₀)

end Mode

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

