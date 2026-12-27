import BSV2.AppendixScalePublish

/-! One fixed-size record per raw layer. The common axis, gate, relation,
mask and rank tables are below the output directory. A single arithmetic
progression allocates both kinds of installation, including scratch. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize)
variable {b B U l G F N V t p e i n : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}

structure Ports where
  radix : ℕ
  gate : ℕ
  inv : ℕ
  front : ℕ
  mask : ℕ
  rank : ℕ
  input : ℕ
  directory : ℕ
  tables : ℕ

def width (G F U : ℕ) := 1+G*F+G*F*U
def offset (G F N U : ℕ) := max (N+N*U+Axis.room U) (Grid.Clock.extent G F)
def pitch (G F N V U : ℕ) :=
  offset G F N U + max (V+V*U) (Grid.reserved N)

def Ports.record (d : Ports) (G F U i : ℕ) := d.input+i*width G F U
def Ports.block (d : Ports) (G F N V U i : ℕ) := d.tables+i*pitch G F N V U

inductive Layer (I : Fin G → Type) (E : Type)
  | mono (M : ∀ i, Mono (I i) E)
  | shear (M : ∀ i, Sync.Match (I i))

variable {d : Ports} {x : Layer I E} {xs : List (Layer I E)}

noncomputable def Layer.ticket (t V : ℕ) : Layer I E → Ticket I E
  | .mono M => .mono M t (t+V)
  | .shear M => .shear (Grid.Clock.pairs M) t

noncomputable def tickets (d : Ports) (F N V U : ℕ) (xs : List (Layer I E)) :=
  List.ofFn fun i : Fin xs.length =>
    (xs.get i).ticket (d.block G F N V U i.val+offset G F N U) V

omit [CommRing E] in
theorem tickets_length : (tickets d F N V U xs).length=xs.length := List.length_ofFn

structure Common (W : PowerVec (ZMod b) E U) (C : Radix.Letters I) (h : Whole J S)
    (d : Ports) (m : Mem) : Prop where
  mapping : Mapping (home C h) m d.mask d.rank
  ranks : d.rank+mapSize (total I) ≤ d.directory
  gates : d.gate+G ≤ d.directory
  gate : ∀ i : Fin G, m (d.gate+i.val)=if i∈J then 1 else 0
  tables : Tables m d.inv d.front U W.relation
  inverse : d.inv+U ≤ d.directory
  front : d.front+U ≤ d.directory

def Layer.Raw (W : PowerVec (ZMod b) E U) (C : Radix.Letters I)
    (d : Ports) (F p : ℕ) (m : Mem) : Layer I E → Prop
  | .mono M => m p=0 ∧ Axis.Rows W C M m d.radix F (p+1) (p+1+G*F) d.directory
  | .shear M => m p=1 ∧ Grid.Clock.Rows C M m d.radix (p+1) F d.directory

structure Room (d : Ports) (b B l G F N V U n : ℕ) : Prop where
  fit : Fit b 1 B l (2*U)
  stride : F ≤ B
  size : 0 < N
  full : N ≤ B
  selected : V ≤ B
  inputs : d.record G F U n ≤ d.directory
  entries : entryAt d.directory n ≤ d.tables
  stop : d.block G F N V U n ≤ B

theorem Common.retain (h : Whole J S) (hc : Common W C h d m)
    (hk : ∀ j < d.directory, v j=m j) : Common W C h d v := by
  have hg := hc.gates
  refine ⟨hc.mapping.transfer (fun j hj => hk _ (hj.trans_le hc.ranks)),hc.ranks,hg,?_,
    ⟨hc.tables.degree,fun j => (hk _ (by have := hc.front;omega)).trans (hc.tables.front j),
      fun j => (hk _ (by have := hc.inverse;omega)).trans (hc.tables.inverse j)⟩,hc.inverse,hc.front⟩
  intro i
  rw [hk _ (by omega),hc.gate]

theorem Common.axis (h : Whole J S) (hc : Common W C h d m) :
    Axis.Mask J m d.gate d.directory := by
  have hd := hc.ranks
  unfold mapSize at hd
  refine ⟨hc.gates,?_,?_⟩
  · intro i
    rw [hc.gate]
    split <;> omega
  · intro i
    simp [hc.gate]

theorem Common.sites (h : Whole J S) (hc : Common W C h d m) (Q : Pairs I) :
    Grid.Mask (layout C Q h) m d.mask d.directory := by
  have hr := hc.ranks
  exact ⟨hc.mapping.mask.room.trans (by omega),hc.mapping.mask.atSite⟩

omit [∀ i, DecidableEq (I i)] in
theorem Layer.Raw.retain (hx : x.Raw W C d F p m) (hp : p<d.directory)
    (hk : ∀ j < d.directory, v j=m j) : x.Raw W C d F p v := by
  cases x with
  | mono M => exact ⟨(hk p hp).trans hx.1,hx.2.transfer hk⟩
  | shear M => exact ⟨(hk p hp).trans hx.1,hx.2.transfer hk⟩

theorem Room.limits (hr : Room d b B l G F N V U n) (hi : i<n) :
    d.record G F U i+width G F U ≤ d.directory ∧
    entryAt d.directory i+3 ≤ d.tables ∧
    d.block G F N V U i+pitch G F N V U ≤ B := by
  have endAt (a w : ℕ) : a+i*w+w≤a+n*w := by
    rw [Nat.add_assoc,← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right w hi) a
  exact ⟨(endAt ..).trans hr.inputs,(endAt ..).trans hr.entries,(endAt ..).trans hr.stop⟩

theorem extend_inventory {ts : List (Ticket I E)} (h : Whole J S)
    (old : BuildInventory W C h ts m e p t) (ht : t≤n) :
    BuildInventory W C h ts m e p n :=
  ⟨old.inventory.weaken h ht,old.dir.trans ht,old.floor⟩

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
