import BSV2.AppendixGridClockMany

/-! Setup once, reuse for all packs. For each independent original
input the result is exactly Coding.selected of the pair product (or
its transpose). The uniform outer charges include all setup calls. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G n r i j k b B t a u N F h c : ℕ} {m s w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Sync.Match (I i)}
variable [∀ i, DecidableEq (I i)]
variable {T : ∀ i, Sync.Match (I i)} {a' : ℕ}
variable {d l : ℕ} {J : Finset (Fin G)}
variable {P : Bank.Plan b} {e L z R : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {X : Coding.Cell I e → V b L}
open Boundary
variable {Y : Batch.Packs I b e k L}

def shared (driver : Bank.Driver) := Cmd.seq setupSweep (batchReplay driver)

theorem shared_ok [NeZero b] (s : Mem) (p : Bool) (hp : P.Sound) (hr : P.ready m)
    (hx : Rows C T m r a F c) (hy : Rows C M m r a' F c)
    (hd : 0 < d) (hj : j < G/d) (hc : c ≤ h) (hN : 0<total I)
    (hb : Score.ceiling l G ≤ B) (env : Multiple P G F (total I) B e k L h u z R)
    (A : PowerVec (ZMod b) E e) (hi : Batch.Stored C m u Y) :
    let J := chunk G d j
    ∃ v w, Cmd.Runs m (manyRegs s r a a' F h G d j l e L P.base u z p k) B
        (setupSweepTime (total I) G F+298+batchCost P C T M J l e k L) w (shared P.driver) ∧
      Keeps h (setupSweepSize (total I) G F) m v ∧
      Bank.Protect z (e*total I+total I+R) u (Batch.span k L e (total I)) v w ∧ P.ready w ∧
      Installed C T M J l w h F ∧
      Batch.Stored C w u (Batch.outcome (Clock.pairs M) (sink T J l) A p Y) := by
  let q := frame (push s k) [e,L,P.base,u,z,p.toNat]
  have hG : 0<G := Nat.zero_lt_of_lt (hj.trans_le (Nat.div_le_self G d))
  have ht := env.table
  have hu := env.data
  have hz := env.peak
  obtain ⟨v,rv,kv,yv⟩ := setupSweep_ok q hx hy hd hj hc (by omega) hb hN
  have hrv := hp.stable hr kv env.cache
  have hiv := hi.transfer (w:=v) (fun i _ => kv _ (Or.inr (by omega)))
  obtain ⟨w,rw',hv⟩ := batchReplay_ok s p r a a' d j yv env hp hrv hG hN hb A hiv
  exact ⟨v,w,(Cmd.seq_ok rv rw').mono (by omega),kv,hv⟩

theorem shared_budget [NeZero b] {A₀ q : ℕ} {α : ℝ} (s : Mem) (p : Bool)
    (hp : P.Sound) (hr : P.ready m) (hx : Rows C T m r a F c) (hy : Rows C M m r a' F c)
    (hd : 0 < d) (hj : j < G/d) (hc : c ≤ h) (hN : 0<total I)
    (hb : Score.ceiling l G ≤ B) (env : Multiple P G F (total I) B e k L h u z R)
    (A : PowerVec (ZMod b) E e) (X₀ : Fin k → Coding.Cell I e → ZMod b)
    (hi : Batch.Stored C m u (Batch.tiled env.lanes X₀))
    (hpay : Bank.Paid P A₀ α) (ha : 0 ≤ α) (hl : A₀+135+417 ≤ l^q) (he : 0<e) :
    let J := chunk G d j
    let ψ := Score.signs (Clock.pairs T)
    ∃ v w Y, Cmd.Runs m (manyRegs s r a a' F h G d j l e L P.base u z p k) B
        (setupSweepTime (total I) G F+315+
          chunks k L*SparseCount.scan (denseCap e l q α) ψ l d j) w (shared P.driver) ∧
      Keeps h (setupSweepSize (total I) G F) m v ∧
      Bank.Protect z (e*total I+total I+R) u (Batch.span k L e (total I)) v w ∧ P.ready w ∧
      Installed C T M J l w h F ∧
      Batch.Stored C w u Y ∧ ∀ i : Fin k, Batch.untile env.lanes Y i =
        Coding.selected (matrix (Clock.pairs M) A p) (Coding.strip e (hits ψ J l)) (X₀ i) := by
  obtain ⟨v,w,hv,hk,hw,hr',hx',hy'⟩ := shared_ok s p hp hr hx hy hd hj hc hN hb env A hi
  refine ⟨v,w,_,hv.mono ?_,hk,hw,hr',hx',hy',
    Batch.untile_outcome (Clock.pairs M) _ A p env.lanes X₀⟩
  have ht := Batch.scan_budget hpay ha hl he hN C T M hd hj k L
  unfold batchCost
  omega

end BSV2.Appendix.Gen.Emit.Grid.Clock
