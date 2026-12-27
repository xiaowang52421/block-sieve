import BSV2.AppendixScaleFactoryTags

/-! A caller supplies only a reference matching, polynomial and the
three queried fields. No supplied layer tags or generated tables. -/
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

structure BareSeed (W : PowerVec (ZMod b) E U) (C : Radix.Letters I)
    (T : ∀ i, Sync.Match (I i)) (A : ∀ i, ℕ → Sync.Tick E (I i)) (w : Board)
    (F n : ℕ) (m : Mem) : Prop where
  reference : Grid.Clock.Rows C T m w.ports.radix w.reference F w.ports.input
  polynomial : Raw m w.ports.front (Monic.forward W.relation U)
  query : ∀ t<n, ∀ i x, Query W C A w.ports F t m i x

omit [∀ i, DecidableEq (I i)] in
theorem Headers.query (h : Headers d G F U (2*n) m v)
    (hr : Grid.Clock.Radices I m d.radix F d.input)
    (i : Fin G) (x : I i) (hv : Query W C A d F t m i x) :
    Query W C A d F t v i x := by
  have hi : (C i x).val<F := (C i x).isLt.trans_le (hr.bound i)
  have hslot := Grid.Moves.flat_lt i.isLt hi
  have he := Nat.mul_le_mul_right U (show i.val*F+(C i x).val+1≤G*F from hslot)
  rw [Nat.succ_mul] at he
  constructor
  · rw [h.payload (i:=2*t) (by unfold Ports.srcAt Ports.monoBase;omega)
      (by unfold Ports.srcAt Ports.monoBase width;omega)]
    exact hv.source
  · intro j
    have hj := j.isLt
    rw [h.payload (i:=2*t) (by unfold Ports.scaleAt Ports.monoBase;omega)
      (by unfold Ports.scaleAt Ports.monoBase width;omega)]
    exact hv.scale j
  · rw [h.payload (i:=2*t+1) (by unfold Ports.linkAt Ports.shearBase;omega)
      (by unfold Ports.linkAt Ports.shearBase width;omega)]
    exact hv.link

omit [∀ i, DecidableEq (I i)] in
theorem BareSeed.tagged (hx : BareSeed W C T A (board a G F (total I) U (2*n) k) F n m)
    (h : Headers (board a G F (total I) U (2*n) k).ports G F U (2*n) m v) :
    TickSeed W C T A (board a G F (total I) U (2*n) k) F n v := by
  let w := board a G F (total I) U (2*n) k
  have hlow : w.ports.input ≤ w.mirror := Nat.le_add_right ..
  have keep := h.keeps
  have hr := hx.reference.transfer (w:=v) (fun j hj => keep j (Or.inl hj))
  have hf : w.ports.front+U≤w.ports.input := by simp only [w,board];omega
  have ha := hr.arities
  refine ⟨⟨⟨ha.room.trans hlow,ha.bound,ha.reads⟩,hr.room.trans hlow,hr.entries⟩,
    hx.polynomial.transfer keep (Or.inl hf),⟨?_,?_,?_⟩⟩
  · intro t ht
    exact (h.value (2*t) (by omega)).trans (by omega)
  · intro t ht
    exact (h.value (2*t+1) (by omega)).trans (by omega)
  · intro t ht i x
    have hy := h.query hx.reference.arities i x (hx.query t ht i x)
    exact ⟨hy.source,hy.scale,hy.link⟩

def generated (b l : ℕ) (driver : Bank.Driver) := Cmd.seq tagAll (denseProgram b l driver)

theorem board_memory (a G F N U n k R : ℕ) :
    let w := board a G F N U n k
    a≤w.ports.input ∧ w.ports.input+n*width G F U=w.mirror ∧
    w.mirror≤w.stop N U R := by
  refine ⟨?_,rfl,le_trans ?_ (le_max_left _ _)⟩
  · simp only [board];omega
  · simp only [board,Ports.block,Grid.Score.maskAt];omega

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
