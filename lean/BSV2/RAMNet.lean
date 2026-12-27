import BSV2.RAMDAG
import BSV2.AppendixDAGChain

/-! Existing linear straight-line programs have exactly as many indexed
instructions. The translation is structural. This file does not charge
its own execution to the linear replay bound. -/
namespace BSV2.RAM.Tape
open Planes Appendix.Gen
variable {R I O : Type} [CommRing R] {p b t d B L : ℕ} {m : Mem}

def firstGate (g : Gate R I) : DAG R I (Option I) where
  count := 1
  gate _ := ⟨g.a,g.left.map Sum.inl,g.b,g.right.map Sum.inl⟩
  output
    | none => some (.inr 0)
    | some i => some (.inl i)

omit [CommRing R] in
theorem first_before (r : Option I) (i : ℕ) : Before i (r.map Sum.inl) := by
  cases r <;> intro j <;> simp

theorem read_initial (x : I → R) (w : ℕ → R) (i : Option I) :
    read (Sum.elim x w) (i.map Sum.inl) = read x i := by cases i <;> rfl

theorem first_good (g : Gate R I) : (firstGate g).Good g.next := by
  refine ⟨⟨fun j => ⟨first_before g.left j.val,first_before g.right j.val⟩,?_⟩,
    fun x => ⟨fun _ => g.run x,?_,?_⟩⟩
  · rintro (_|i) j <;> simp [firstGate]
    omega
  · intro i
    simp only [firstGate,Gate.run,read_initial]
  · rintro (_|i) <;> rfl

def flatten {I : Type} : Net R I O → DAG R I O
  | .finish f => DAG.wire f
  | .gate g p => (firstGate g).seq (flatten p)

omit [CommRing R] in
theorem flatten_size (P : Net R I O) : (flatten P).count = P.size := by
  induction P with
  | finish => rfl
  | gate g p ih =>
    rw [flatten,Net.size]
    change 1+(flatten p).count = p.size+1
    rw [ih,Nat.add_comm]

theorem flatten_correct (P : Net R I O) : (flatten P).Good P.run := by
  induction P with
  | finish f => exact DAG.wire_good f
  | gate g p ih =>
    rw [flatten]
    exact (first_good g).seq ih

theorem run_net_ok [NeZero b] (s : Mem) {P : Net (ZMod b) I O}
    {e : I ≃ Fin p} {x : I → V b L} (h : Room b L B t d (p+1) P.size)
    (hc : t+4*P.size ≤ d) (hg : Recorded m t (lower e (flatten P))) (hx : Loaded e m d x) :
    ∃ w, Cmd.Runs m (regs s L t d (p+1) P.size) B (20+P.size*perGate b) w (runDAG b) ∧
      Keeps (d+p) (P.size+1) m w ∧ Answers e d (flatten P) P.run x w := by
  have he := flatten_size P
  have hr := run_dag_ok s (by rwa [he]) (by rwa [he]) hg hx (flatten_correct P)
  rwa [he] at hr

end BSV2.RAM.Tape
