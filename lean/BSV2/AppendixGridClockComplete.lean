import BSV2.AppendixGridClockCall

/-! An executable, fully materialized scan from the row arrays to
the selected product or its transposed matrix. Unlike a single
partial operation, this covers all axes of the tensor. -/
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
open Moves

def replay (driver : Bank.Driver) := Cmd.call addresses (Sweep.run driver)
def complete (driver : Bank.Driver) := Cmd.seq setupSweep (replay driver)
def overhead (N G F : ℕ) := setupSweepTime N G F+272

noncomputable def scanTicks (P : Bank.Plan b) (C : Radix.Letters I)
    (T M : ∀ i, Sync.Match (I i)) (J : Finset (Fin G)) (l e : ℕ) :=
  Sweep.time P C (Clock.pairs M) (eligible_hits (Score.signs (Clock.pairs T)) J l) e

theorem replay_ok [NeZero b] (s : Mem) (p : Bool) (r a a' d j : ℕ)
    (hx : Installed C T M J l m h F)
    (env : Available P G F (total I) B e L h u z R) (hp : P.Sound) (hr : P.ready m)
    (hG : 0<G) (hN : 0<total I) (hb : Score.ceiling l G ≤ B)
    (A : PowerVec (ZMod b) E e) (hi : Physical C m u X) :
    ∃ w, Cmd.Runs m (runRegs s r a a' F h G d j l e L P.base u z p) B
        (272+scanTicks P C T M J l e) w (replay P.driver) ∧
      Bank.Protect z (e*total I+total I+R) u (e*total I) m w ∧ P.ready w ∧
      Installed C T M J l w h F ∧
      Physical C w u (Sweep.result (Clock.pairs M) (sink T J l) A p X) := by
  let f := runRegs s r a a' F h G d j l e L P.base u z p
  obtain ⟨w,hw,hv⟩ := hx.sweep env hp hr f p A hi
  exact ⟨w,Cmd.call_ok (addresses_ok s p r a a' d j hx env hp hG hN hb) hw,hv⟩

theorem complete_ok [NeZero b] (s : Mem) (p : Bool) (hp : P.Sound) (hr : P.ready m)
    (hx : Rows C T m r a F c) (hy : Rows C M m r a' F c)
    (hd : 0 < d) (hj : j < G/d) (hc : c ≤ h) (hN : 0<total I)
    (hb : Score.ceiling l G ≤ B) (env : Available P G F (total I) B e L h u z R)
    (A : PowerVec (ZMod b) E e) (hi : Physical C m u X) :
    let J := chunk G d j
    ∃ v w, Cmd.Runs m (runRegs s r a a' F h G d j l e L P.base u z p) B
        (overhead (total I) G F+scanTicks P C T M J l e) w (complete P.driver) ∧
      Keeps h (setupSweepSize (total I) G F) m v ∧
      Bank.Protect z (e*total I+total I+R) u (e*total I) v w ∧ P.ready w ∧
      Installed C T M J l w h F ∧
      Physical C w u (Sweep.result (Clock.pairs M) (sink T J l) A p X) := by
  let q := frame s [e,L,P.base,u,z,p.toNat]
  have hG : 0<G := Nat.zero_lt_of_lt (hj.trans_le (Nat.div_le_self G d))
  have ht := env.table
  have hu := env.data
  have hz := env.peak
  obtain ⟨v,rv,kv,yv⟩ := setupSweep_ok q hx hy hd hj hc (by omega) hb hN
  have hrv := hp.stable hr kv env.cache
  have hiv := hi.transfer (w:=v) (fun i _ => kv _ (Or.inr (by omega)))
  obtain ⟨w,rw',hv⟩ := replay_ok s p r a a' d j yv env hp hrv hG hN hb A hiv
  exact ⟨v,w,(Cmd.seq_ok rv rw').mono (by unfold overhead;omega),kv,hv⟩

theorem scan_cost {A₀ q : ℕ} {α : ℝ} (hp : Bank.Paid P A₀ α)
    (ha : 0 ≤ α) (hc : A₀+135+417 ≤ l^q) (he : 0<e) (hN : 0<total I)
    (C : Radix.Letters I) (T M : ∀ i, Sync.Match (I i)) (hd : 0 < d) (hj : j < G/d) :
    272+scanTicks P C T M (chunk G d j) l e ≤
      SparseCount.scan (denseCap e l q α) (Score.signs (Clock.pairs T)) l d j := by
  let J := chunk G d j
  let Q := Clock.pairs M
  let w := Score.signs (Clock.pairs T)
  let S := hits w J l
  let hs := eligible_hits w J l
  let t := 358+22*e*S.card+29*e*total I
  have hn := Nat.mul_pos he hN
  have hv := Nat.mul_le_mul_left e (show S.card ≤ total I from card_le_univ _)
  have ht : t+8 ≤ 417*e*(univ : Finset (Address I)).card := by
    rw [card_univ]
    change t+8 ≤ 417*e*total I
    unfold t
    nlinarith only [hn,hv]
  have h₁ : t+charge P (Sweep.front C Q J) e ≤ denseCap e l q α (total I) J.card := by
    have h := Sweep.first_extra hp ha hc C Q e (eligible_all J) ht
    rw [card_univ] at h
    exact h
  have h₂ : charge P (Sweep.rear C Q hs) e ≤ 8+denseCap e l q α S.card (Jᶜ).card :=
    partial_cap hp ha (by omega : A₀+135 ≤ l^q) C Q e hs
  have hj' : J.card=d := chunk_card hd hj
  rw [hj'] at h₁
  rw [card_compl,Fintype.card_fin,hj'] at h₂
  change 272+Sweep.time P C Q hs e ≤ denseCap e l q α (total I) d+
      denseCap e l q α S.card (G-d)
  unfold Sweep.time
  unfold t at h₁
  dsimp only [S] at *
  omega

end BSV2.Appendix.Gen.Emit.Grid.Clock
