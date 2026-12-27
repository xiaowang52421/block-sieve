import BSV2.AppendixScaleFactorySliceKeep

/-! An exact one-portion theorem over arbitrary word and time bounds.
The clock before analytic majorization remains available for tests. -/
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

structure Bounds (P : Bank.Plan b) (B L l a G F N U n k R D j ell : ℕ) : Prop where
  size : 0<N
  order : 0<U
  stride : F≤N
  radix : l=2 ∨ l=3
  unit : IsUnit (l:ZMod b)
  base : P.stop≤a
  capacity : Grid.Clock.capacity P N R
  width : 0<D
  index : j<G/D
  sound : P.Sound
  room : denseNeed a b L G F N U (2*n) k R ell ≤ B

def buf (a G F N U n k R : ℕ) := (board a G F N U (2*n) k).stop N U R

def start (s : Mem) (P : Bank.Plan b) (a L G F N U n k R D j ell : ℕ) (neg rev : Bool) :=
  (board a G F N U (2*n) k).startRegs (push s (buf a G F N U n k R)) P L G F N U
    (2*n) k D j ell neg rev

variable (mode : Slice)

noncomputable def exactTime (P : Bank.Plan b) (A : ∀ i, ℕ → Sync.Tick E (I i))
    (w : ∀ i, I i → ℤ) (a F U n k D j ell : ℕ) :=
  let J := chunk G D j
  let d := (board a G F (total I) U (2*n) k).ports
  denseTime P d F U (mode.axes J) (mode.sites w J ell) (layers A n) k+
    blankTime (total I) U k

noncomputable def action (W : PowerVec (ZMod b) E U) (M : Tensor.Family I E)
    (w : ∀ i, I i → ℤ) (J : Finset (Fin G)) (ell : ℕ) (rev : Bool)
    (Y : Fin k → Address I × Fin U → V b L) :=
  mode.value J w ell rev (W.expandMatrix (partialOp M (mode.axes J))) Y

theorem exact_run [Fact (1<b)] [NeZero L] (s : Mem) (neg rev : Bool)
    (h : Bounds P B L l a G F (total I) U n k R D j ell)
    (hx : Resident P W C T A (board a G F (total I) U (2*n) k) F n m)
    (hm : ∀ i, Sync.run (A i) n=(M i).mulVec)
    (Y : Fin k → Address I × Fin U → V b L)
    (hy : Transit.WholeData C m (buf a G F (total I) U n k R) Y) :
    let w := board a G F (total I) U (2*n) k
    let p' := buf a G F (total I) U n k R
    let code := start s P a L G F (total I) U n k R D j ell neg rev
    ∃ v, Cmd.Runs m code B (mode.exactTime P A (weights T neg) a F U n k D j ell)
        v (mode.run b l P.driver) ∧
      Untouched w.mirror (p'+k*(U*total I)) m v ∧
      Resident P W C T A w F n v ∧
      Transit.WholeData C v p' (mode.action W M (weights T neg) (chunk G D j) ell rev Y) := by
  let w := board a G F (total I) U (2*n) k
  let J := chunk G D j
  let S := mode.sites (weights T neg) J ell
  have hV : S.card≤total I := card_le_univ _
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h.room
  have hr := board_room h.size hV h.order h.radix h.unit h.base h.capacity h.width h.index h₁
  have hstop := (board_frame (a:=a) (G:=G) (F:=F) (n:=2*n) (U:=U) (k:=k) (R:=R) hV).2.2.2
  have hrun := mode.run_ok (xs:=layers A n) (T:=T) (W:=W) (C:=C) (d:=w.ports)
    (a:=w.reference) (m:=m) (t:=w.mirror) (o:=w.alphabet) (g:=w.switches)
    (u:=w.data) (z:=w.temp) (f:=w.gate) (P:=P) (B:=B) (L:=L) (l:=l) (F:=F)
    (R:=R) (k:=k) (D:=D) (j:=j) (ell:=ell) (p₀:=w.stop (total I) U R) s neg rev
  rw [layers_length] at hrun
  obtain ⟨v,hv,hk,hout⟩ := hrun hr hstop h₂ h.sound hx.ready hx.inputs.seed Y hy
  rw [layers_matrix W _ hm] at hout
  exact ⟨v,hv,hk,hx.retain h.sound h.base hk,hout⟩

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

