import BSV2.AppendixScaleFactoryTicks

/-! Convert exactly the three physical queries for each live axis
letter into raw records. The padding cells have no specification. -/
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

theorem Ports.record_bound (hr : d.record G F U n≤t) (hi : i<n) :
    d.record G F U i+width G F U≤t := by
  apply le_trans _ hr
  unfold Ports.record
  rw [Nat.add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _

omit [∀ i, DecidableEq (I i)] in
theorem TickRows.records (hx : TickRows W C A d F n m)
    (ha : Grid.Clock.Radices I m d.radix F d.directory)
    (hr : d.record G F U (2*n)≤d.directory) :
    Records W C d F m (layers A n) := by
  have mono (t : ℕ) (ht : t<n) :
      ((layers A n)[2*t]'(by rw [layers_length];omega)).Raw W C d F (d.monoBase G F U t) m := by
    rw [(layers_at A ht).1]
    have hb := Ports.record_bound hr (show 2*t<2*n by omega)
    unfold width at hb
    exact ⟨hx.mono t ht,⟨ha,by unfold Ports.monoBase;omega,by unfold Ports.monoBase;omega,
      fun i x => (hx.query t ht i x).source,fun i x => (hx.query t ht i x).scale⟩⟩
  have shear (t : ℕ) (ht : t<n) :
      ((layers A n)[2*t+1]'(by rw [layers_length];omega)).Raw W C d F (d.shearBase G F U t) m := by
    rw [(layers_at A ht).2]
    have hb := Ports.record_bound hr (show 2*t+1<2*n by omega)
    unfold width at hb
    exact ⟨hx.shear t ht,⟨ha,by unfold Ports.shearBase;omega,
      fun i x => (hx.query t ht i x).link⟩⟩
  intro i hi
  have hn : i<2*n := by rwa [layers_length] at hi
  obtain ⟨t,ht,he⟩ : ∃ t<n, i=2*t ∨ i=2*t+1 := ⟨i/2,by omega,by omega⟩
  rcases he with rfl|rfl
  · exact mono t ht
  · exact shear t ht

omit [∀ i, DecidableEq (I i)] in
theorem tickRows_iff (ha : Grid.Clock.Radices I m d.radix F d.directory)
    (hr : d.record G F U (2*n)≤d.directory) :
    TickRows W C A d F n m ↔ Records W C d F m (layers A n) :=
  ⟨fun h => h.records ha hr,Records.tickRows⟩

structure TickSeed (W : PowerVec (ZMod b) E U) (C : Radix.Letters I)
    (T : ∀ i, Sync.Match (I i)) (A : ∀ i, ℕ → Sync.Tick E (I i)) (w : Board)
    (F n : ℕ) (m : Mem) : Prop where
  reference : Grid.Clock.Rows C T m w.ports.radix w.reference F w.mirror
  polynomial : Raw m w.ports.front (Monic.forward W.relation U)
  ticks : TickRows W C A {w.ports with directory := w.mirror} F n m

omit [∀ i, DecidableEq (I i)] in
theorem TickSeed.seed (hx : TickSeed W C T A (board a G F (total I) U (2*n) k) F n m) :
    let w := board a G F (total I) U (2*n) k
    Seed W C T w.ports F w.reference w.mirror m (layers A n) := by
  exact ⟨hx.reference,hx.polynomial,by simp only [board];omega,
    hx.ticks.records hx.reference.arities le_rfl⟩

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
