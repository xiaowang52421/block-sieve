import BSV2.AppendixGridBatchRun

/-! One installed layout for any number of complete or truncated
packs. k is the number of independent scalar inputs in all packs. -/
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

structure Multiple (P : Bank.Plan b) (G F N B e k L h u z R : ℕ) : Prop where
  space : Planes.Space b L B
  lanes : 0<L
  rank : e ≤ B
  count : k ≤ B
  cache : P.stop ≤ h
  table : h+setupSweepSize N G F ≤ u
  data : u+Batch.span k L e N ≤ z
  peak : z+e*N+N+R ≤ B
  widths : capacity P N R

theorem Multiple.one (env : Multiple P G F N B e k L h u z R) (hk : k ≠ 0) :
    Available P G F N B e L h u z R := by
  have h₀ : 0 < chunks k L := by
    by_contra! hs
    have := (chunk_minimal k 0 env.lanes).mp hs
    omega
  exact ⟨env.space,env.rank,env.cache,env.table,
    (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ h₀) _).trans env.data,env.peak,env.widths⟩

theorem Multiple.room (env : Multiple P G F (total I) B e k L h u z R)
    (C : Radix.Letters I) (T M : ∀ i, Sync.Match (I i)) (J : Finset (Fin G)) (l : ℕ) :
    Batch.Room P C (Clock.pairs M) (eligible_hits (Score.signs (Clock.pairs T)) J l) B e k L
      (firstAt h (total I) G F) (ledgerAt h (total I) G F) (h+buildSize (total I) G F)
      u z R := by
  have hh := env.table
  have hc := env.cache
  obtain ⟨h₁,h₂,h₃⟩ := boundaries h (total I) G F
  exact ⟨env.space,env.lanes,env.rank,env.count,by omega,h₁.trans hh,h₂.trans hh,h₃.trans hh,
    env.data,env.peak,env.widths.every _,env.widths.every _⟩

noncomputable def batchCost (P : Bank.Plan b) (C : Radix.Letters I)
    (T M : ∀ i, Sync.Match (I i)) (J : Finset (Fin G)) (l e k L : ℕ) :=
  Batch.cost P C (Clock.pairs M) (eligible_hits (Score.signs (Clock.pairs T)) J l) e k L

theorem Installed.batch [NeZero b] (hx : Installed C T M J l m h F)
    (env : Multiple P G F (total I) B e k L h u z R) (hp : P.Sound) (hr : P.ready m)
    (s : Mem) (p : Bool) (A : PowerVec (ZMod b) E e) (hi : Batch.Stored C m u Y) :
    ∃ w, Cmd.Runs m (Batch.regs s e k L P.base (firstAt h (total I) G F)
        (ledgerAt h (total I) G F) (hitAt h G F) (h+buildSize (total I) G F)
        u z p) B (batchCost P C T M J l e k L) w (Batch.run P.driver) ∧
      Bank.Protect z (e*total I+total I+R) u (Batch.span k L e (total I)) m w ∧ P.ready w ∧
      Installed C T M J l w h F ∧
      Batch.Stored C w u (Batch.outcome (Clock.pairs M) (sink T J l) A p Y) := by
  obtain ⟨w,hw,hk,hr',_,hy⟩ := Batch.run_ok (env.room C T M J l) hp s p hr hx.stored A hi
  refine ⟨w,hw,hk,hr',hx.transfer ?_,hy⟩
  intro i ht
  have := env.data
  have := env.table
  exact hk i (Or.inl (by omega)) (Or.inl (by omega))

end BSV2.Appendix.Gen.Emit.Grid.Clock
