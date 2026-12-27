import BSV2.AppendixScaleFactoryWord

/-! No choice of a schedule: use the actual synchronized tick sequence
supplied by the caller, in chronological order. -/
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

def layers (A : ∀ i, ℕ → Sync.Tick E (I i)) : ℕ → List (Layer I E)
  | 0 => []
  | n+1 => layers A n ++ [.mono (fun i => (A i n).asMono),.shear (fun i => (A i n).combine)]

omit [CommRing E] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem layers_length (A : ∀ i, ℕ → Sync.Tick E (I i)) (n : ℕ) : (layers A n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [layers,List.length_append,List.length_cons,List.length_nil,ih];omega

omit [CommRing E] in
theorem layers_pieces (A : ∀ i, ℕ → Sync.Tick E (I i)) (n : ℕ) :
    (layers A n).map Layer.piece=Sync.synchronize A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layers,List.map_append,ih,Sync.synchronize]
    rfl

theorem layers_chain (h : ∀ i, Sync.run (A i) n=(M i).mulVec) :
    chain ((layers A n).map Layer.piece)=M := by
  rw [layers_pieces]
  funext i
  exact Matrix.mulVec_injective ((Sync.synchronized_action A n i).trans (h i))

theorem layers_matrix (W : PowerVec (ZMod b) E U) (J : Finset (Fin G))
    (h : ∀ i, Sync.run (A i) n=(M i).mulVec) :
    chainMatrix W J ((layers A n).map Layer.piece)=W.expandMatrix (partialOp M J) := by
  rw [chainMatrix,layers_chain h]

omit [CommRing E] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem layers_at (A : ∀ i, ℕ → Sync.Tick E (I i)) (ht : t<n) :
    (layers A n)[2*t]'(by rw [layers_length];omega)=.mono (fun i => (A i t).asMono) ∧
    (layers A n)[2*t+1]'(by rw [layers_length];omega)=.shear (fun i => (A i t).combine) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : t=n
    · subst t
      simp only [layers]
      rw [List.getElem_append_right (by rw [layers_length]),
        List.getElem_append_right (by rw [layers_length];omega)]
      simp [layers_length]
    · simp only [layers]
      rw [List.getElem_append_left (by rw [layers_length];omega),
        List.getElem_append_left (by rw [layers_length];omega)]
      exact ih (by omega)

def Ports.monoBase (d : Ports) (G F U t : ℕ) := d.record G F U (2*t)
def Ports.shearBase (d : Ports) (G F U t : ℕ) := d.record G F U (2*t+1)
def Ports.srcAt (d : Ports) (G F U t i x : ℕ) := d.monoBase G F U t+1+(i*F+x)
def Ports.scaleAt (d : Ports) (G F U t i x : ℕ) := d.monoBase G F U t+1+G*F+(i*F+x)*U
def Ports.linkAt (d : Ports) (G F U t i x : ℕ) := d.shearBase G F U t+1+i*F+x

structure Query (W : PowerVec (ZMod b) E U) (C : Radix.Letters I)
    (A : ∀ i, ℕ → Sync.Tick E (I i)) (d : Ports) (F t : ℕ) (m : Mem)
    (i : Fin G) (x : I i) : Prop where
  source : m (d.srcAt G F U t i.val (C i x).val)=(C i ((A i t).src x)).val
  scale : Raw m (d.scaleAt G F U t i.val (C i x).val) (W.encode ((A i t).scale x))
  link : m (d.linkAt G F U t i.val (C i x).val)=Grid.Clock.encoded (C i) (A i t).combine x

structure TickRows (W : PowerVec (ZMod b) E U) (C : Radix.Letters I)
    (A : ∀ i, ℕ → Sync.Tick E (I i)) (d : Ports) (F n : ℕ) (m : Mem) : Prop where
  mono : ∀ t<n, m (d.monoBase G F U t)=0
  shear : ∀ t<n, m (d.shearBase G F U t)=1
  query : ∀ t<n, ∀ i x, Query W C A d F t m i x

omit [∀ i, DecidableEq (I i)] in
theorem Records.tickRows (hx : Records W C d F m (layers A n)) : TickRows W C A d F n m := by
  have rows (t : ℕ) (ht : t<n) := And.intro
    (hx (2*t) (by rw [layers_length];omega)) (hx (2*t+1) (by rw [layers_length];omega))
  have one (t : ℕ) (ht : t<n) :=
    (layers_at A ht).1 ▸ (rows t ht).1
  have two (t : ℕ) (ht : t<n) :=
    (layers_at A ht).2 ▸ (rows t ht).2
  exact ⟨fun t ht => (one t ht).1,fun t ht => (two t ht).1,fun t ht i x =>
    ⟨(one t ht).2.letter i x,(one t ht).2.coeff i x,(two t ht).2.entries i x⟩⟩

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
