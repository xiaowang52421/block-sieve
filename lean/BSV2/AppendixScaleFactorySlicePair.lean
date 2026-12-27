import BSV2.AppendixScaleFactorySliceAdjoint

/-! The same tagged input and workspace serve both portions. The
adjoint bit changes their order at runtime. -/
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

def ordered (b l : ℕ) (driver : Bank.Driver) (adj : Bool) :=
  Cmd.seq ((first adj).run b l driver) ((last adj).run b l driver)

def pair (b l : ℕ) (driver : Bank.Driver) :=
  Cmd.branch (reg 33) (ordered b l driver true) (ordered b l driver false)

noncomputable def pairTime (P : Bank.Plan b) (A : ∀ i, ℕ → Sync.Tick E (I i))
    (w : ∀ i, I i → ℤ) (a F U n k D j ell : ℕ) :=
  2+((entire false).exactTime P A w a F U n k D j ell+
    restricted.exactTime P A w a F U n k D j ell)

theorem Bounds.positive (h : Bounds P B L l a G F N U n k R D j ell) : 1≤B := by
  have h₁ : 2^32≤B := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_left ..).trans
    ((le_max_left ..).trans (max_le_iff.mp h.room).1)))
  omega

theorem ordered_ok [Fact (1<b)] [NeZero L] (s : Mem) (neg adj rev : Bool)
    (h : Bounds P B L l a G F (total I) U n k R D j ell)
    (hx : Resident P W C T A (board a G F (total I) U (2*n) k) F n m)
    (hm : ∀ i, Sync.run (A i) n=(M i).mulVec)
    (Y : Batch I b U k L) (hy : Transit.WholeData C m (buf a G F (total I) U n k R) Y) :
    let w := board a G F (total I) U (2*n) k
    let p' := buf a G F (total I) U n k R
    let code := start s P a L G F (total I) U n k R D j ell neg (direction adj rev)
    ∃ v, Cmd.Runs m code B (pairTime P A (weights T neg) a F U n k D j ell-2)
        v (ordered b l P.driver adj) ∧
      Untouched w.mirror (p'+k*(U*total I)) m v ∧
      Resident P W C T A w F n v ∧
      Transit.WholeData C v p' (result W M (weights T neg) (chunk G D j) ell adj rev Y) := by
  obtain ⟨v,hv,hvk,hvr,hvy⟩ := (first adj).exact_run s neg (direction adj rev) h hx hm Y hy
  obtain ⟨z,hz,hzk,hzr,hzy⟩ := (last adj).exact_run s neg (direction adj rev) h hvr hm _ hvy
  rw [compose] at hzy
  refine ⟨z,(Cmd.seq_ok hv hz).mono ?_,hvk.join hzk,hzr,hzy⟩
  cases adj <;> simp [pairTime,first,last,Nat.add_comm]

theorem pair_ok [Fact (1<b)] [NeZero L] (s : Mem) (neg adj rev : Bool)
    (h : Bounds P B L l a G F (total I) U n k R D j ell)
    (hx : Resident P W C T A (board a G F (total I) U (2*n) k) F n m)
    (hm : ∀ i, Sync.run (A i) n=(M i).mulVec)
    (Y : Batch I b U k L) (hy : Transit.WholeData C m (buf a G F (total I) U n k R) Y) :
    let w := board a G F (total I) U (2*n) k
    let p' := buf a G F (total I) U n k R
    let code := start (push s adj.toNat) P a L G F (total I) U n k R D j ell neg (direction adj rev)
    ∃ v, Cmd.Runs m code B (pairTime P A (weights T neg) a F U n k D j ell)
        v (pair b l P.driver) ∧
      Untouched w.mirror (p'+k*(U*total I)) m v ∧
      Resident P W C T A w F n v ∧
      Transit.WholeData C v p' (result W M (weights T neg) (chunk G D j) ell adj rev Y) := by
  let code := start (push s adj.toNat) P a L G F (total I) U n k R D j ell neg (direction adj rev)
  have hr := slot_ok m 33 (s:=code) (x:=adj.toNat) rfl (adj.toNat_le.trans h.positive)
  obtain ⟨v,hv,hout⟩ := ordered_ok (push s adj.toNat) neg adj rev h hx hm Y hy
  refine ⟨v,?_,hout⟩
  cases adj with
  | false => exact (Cmd.no_ok hr _ hv).mono (by unfold pairTime;omega)
  | true => exact (Cmd.yes_ok hr (by decide) hv _).mono (by unfold pairTime;omega)

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

