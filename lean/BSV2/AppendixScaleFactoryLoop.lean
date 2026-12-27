import BSV2.AppendixScaleFactoryOne

/-! Registers 0 through 12 are shared with activeWalk. The loop uses
only its own counter and a constant number of arithmetic expressions
to pass a record, output block and descriptor position to one. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize)
variable {b B U l G F N V t p e i n : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {d : Ports} {x : Layer I E} {xs : List (Layer I E)} {ts : List (Ticket I E)}

structure Replay where
  lanes : ℕ
  bank : ℕ
  data : ℕ
  columns : ℕ
  gates : ℕ
  rev : Bool
  groups : ℕ

def extra (s : Mem) (d : Ports) (G F N V U : ℕ) :=
  frame s [G,F,N,d.radix,d.gate,d.rank,d.mask,d.input,d.tables,width G F U,
    pitch G F N V U,offset G F N U]

def regs (s : Mem) (d : Ports) (q : Replay) (G F N V U n : ℕ) :=
  manyWalkRegs (extra s d G F N V U) U V q.lanes d.inv d.front q.bank d.directory n
    q.data q.columns q.gates q.rev q.groups

def advance (a : ℕ) (step : Expr) := op .add (reg a) (op .mul (reg 0) step)
def operands := [advance 21 (reg 23),advance 22 (reg 24),advance 7 (lit 3),reg 1,reg 14,
  reg 15,reg 17,reg 18,reg 4,reg 5,reg 16,reg 2,reg 19,reg 20,reg 25]
def visitLayer (b l : ℕ) := Cmd.call operands (one b l)
def install (b l : ℕ) := Cmd.repeatN (reg 7) (visitLayer b l)
def installTime (b F N V U : ℕ) (xs : List (Layer I E)) :=
  3+(xs.map fun x => 45+x.time b G F N V U).sum

theorem visit_args (s : Mem) (q : Replay) (h : Whole J S)
    (hr : Room d b B l G F (total I) S.card U n) (hi : i<n)
    (hc : Common W C h d m) (ha : d.radix+G≤d.directory) :
    Args m (push (regs s d q G F (total I) S.card U n) i) B 42
      [d.record G F U i,d.block G F (total I) S.card U i,entryAt d.directory i,
        U,G,F,d.radix,d.gate,d.inv,d.front,total I,S.card,d.rank,d.mask,offset G F (total I) U]
      operands := by
  let f := push (regs s d q G F (total I) S.card U n) i
  have he := hr.entries
  have hs := hr.stop
  have ht := hr.inputs
  obtain ⟨hp,hdir,hb⟩ := hr.limits hi
  have hg := hc.gates
  have hm := hc.mapping.mask.room
  have hq := hc.ranks
  have hu := hr.fit.arithmetic
  have hinv := hc.inverse
  have hfront := hc.front
  have hoff : offset G F (total I) U≤pitch G F (total I) S.card U := Nat.le_add_right ..
  simp only [Ports.record,Ports.block,entryAt] at hp hdir hb he hs ht
  have aᵣ (j y : ℕ) (ht : f j=y) (hy : y≤B) := slot_ok m j (s:=f) ht hy
  have ci := aᵣ 0 i rfl (by omega)
  have cp := add_ok (aᵣ 21 d.input rfl (by omega))
    (mul_ok ci (aᵣ 23 (width G F U) rfl (by omega)) (by omega)) (by omega)
  have ct := add_ok (aᵣ 22 d.tables rfl (by omega))
    (mul_ok ci (aᵣ 24 (pitch G F (total I) S.card U) rfl (by omega)) (by omega)) (by omega)
  have ce := add_ok (aᵣ 7 d.directory rfl (by omega))
    (mul_ok ci (lit_ok m f (show 3≤B by omega)) (by omega)) (by omega)
  exact .cons cp (.cons ct (.cons ce (.cons (aᵣ 1 U rfl (by omega))
    (.cons (aᵣ 14 G rfl (by omega)) (.cons (aᵣ 15 F rfl hr.stride)
      (.cons (aᵣ 17 d.radix rfl (by omega)) (.cons (aᵣ 18 d.gate rfl (by omega))
        (.cons (aᵣ 4 d.inv rfl (by omega)) (.cons (aᵣ 5 d.front rfl (by omega))
          (.cons (aᵣ 16 (total I) rfl hr.full) (.cons (aᵣ 2 S.card rfl hr.selected)
            (.cons (aᵣ 19 d.rank rfl (by omega)) (.cons (aᵣ 20 d.mask rfl (by omega))
              (.cons (aᵣ 25 (offset G F (total I) U) rfl (by omega)) .nil))))))))))))))

omit [∀ i, DecidableEq (I i)] in
theorem Layer.Raw.radix (hx : x.Raw W C d F p m) : d.radix+G≤d.directory := by
  cases x with
  | mono M => exact hx.2.sizes.room
  | shear M => exact hx.2.arities.room

omit [CommRing E] in
theorem ticket_at (hi : i<xs.length) :
    (tickets d F N V U xs)[i]'(by rwa [tickets_length]) =
      xs[i].ticket (d.block G F N V U i+offset G F N U) V := by
  simp only [tickets,List.getElem_ofFn,List.get_eq_getElem]

theorem block_step (d : Ports) (G F N V U i : ℕ) :
    d.block G F N V U (i+1)=d.block G F N V U i+pitch G F N V U := by
  unfold Ports.block
  rw [Nat.succ_mul,Nat.add_assoc]

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
