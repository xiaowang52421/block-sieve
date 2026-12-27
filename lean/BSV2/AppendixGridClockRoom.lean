import BSV2.AppendixGridClockSweep

/-! Scope and word requirements for a complete selected-output scan.
All offsets are computed from the setup directory before execution. -/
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
noncomputable abbrev sink (T : ∀ i, Sync.Match (I i)) (J : Finset (Fin G)) (l : ℕ) :=
  hits (Score.signs (Clock.pairs T)) J l

def capacity (P : Bank.Plan b) (N R : ℕ) :=
  ∀ k, 2^k ≤ N → k ≤ P.cap ∧ P.area k ≤ R

theorem classical_capacity (b N : ℕ) :
    capacity (Bank.standard b 0 (Nat.log 2 N)) N N :=
  fun _ h => ⟨Nat.le_log_of_pow_le (by decide) h,h⟩

theorem rapid_capacity {n S b₀ : ℕ} {A : Machines b₀} {U : Suite A}
    (q : Part b₀) (hc : Bank.Cache U n S t m) (hN : N ≤ Bank.limit (ell n) S) :
    capacity (Bank.optimized U q n S t) N (3*Bank.wordsUsed n S) := by
  intro k hk
  have h : k ≤ Bank.width n S := Nat.le_log_of_pow_le (by decide) (hk.trans hN)
  exact ⟨h,hc.fixedSpace q h⟩

theorem capacity.every (hv : capacity P (total I) R) (D : Layout I) : Score.readyWidth P D R :=
  fun j => hv _ ((Nat.le_add_left ..).trans ((D.disjoint_sites j).trans D.size_le))

structure Available (P : Bank.Plan b) (G F N B e L h u z R : ℕ) : Prop where
  space : Planes.Space b L B
  rank : e ≤ B
  cache : P.stop ≤ h
  table : h+setupSweepSize N G F ≤ u
  data : u+e*N ≤ z
  peak : z+e*N+N+R ≤ B
  widths : capacity P N R

theorem Available.room (env : Available P G F (total I) B e L h u z R)
    (C : Radix.Letters I) (T M : ∀ i, Sync.Match (I i)) (J : Finset (Fin G)) (l : ℕ) :
    Sweep.Room P C (Clock.pairs M) (eligible_hits (Score.signs (Clock.pairs T)) J l) B e L
      (firstAt h (total I) G F) (ledgerAt h (total I) G F) (h+buildSize (total I) G F)
      u z (z+e*total I) R := by
  have hh := env.table
  have hc := env.cache
  obtain ⟨h₁,h₂,h₃⟩ := boundaries h (total I) G F
  have hv : (sink T J l).card ≤ total I := card_le_univ _
  exact ⟨env.space,env.rank,by omega,h₁.trans hh,h₂.trans hh,h₃.trans hh,env.data,
    Nat.add_le_add_left (Nat.mul_le_mul_left e hv) _,env.peak,
    env.widths.every _,env.widths.every _⟩

theorem Installed.sweep [NeZero b] (hx : Installed C T M J l m h F)
    (env : Available P G F (total I) B e L h u z R) (hp : P.Sound) (hr : P.ready m)
    (s : Mem) (p : Bool) (A : PowerVec (ZMod b) E e) (hi : Physical C m u X) :
    ∃ w, Cmd.Runs m (Sweep.regs s e L P.base (firstAt h (total I) G F)
        (ledgerAt h (total I) G F) (hitAt h G F) (h+buildSize (total I) G F)
        u z (z+e*total I) p) B
        (Sweep.time P C (Clock.pairs M) (eligible_hits (Score.signs (Clock.pairs T)) J l) e)
        w (Sweep.run P.driver) ∧
      Bank.Protect z (e*total I+total I+R) u (e*total I) m w ∧ P.ready w ∧
      Installed C T M J l w h F ∧
      Physical C w u (Sweep.result (Clock.pairs M) (sink T J l) A p X) := by
  obtain ⟨w,hw,hk,hr',_,hy⟩ := Sweep.run_ok (env.room C T M J l) hp s p hr hx.stored A hi
  have hv := Nat.mul_le_mul_left e (show (sink T J l).card ≤ total I from card_le_univ _)
  have hf : Bank.Protect z (e*total I+total I+R) u (e*total I) m w := by
    intro i hi hu
    exact hk i hu (by unfold sink at hv;omega) (by omega)
  refine ⟨w,hw,hf,hr',hx.transfer ?_,hy⟩
  intro i ht
  have := env.data
  have := env.table
  exact hf i (Or.inl (by omega)) (Or.inl (by omega))

end BSV2.Appendix.Gen.Emit.Grid.Clock
