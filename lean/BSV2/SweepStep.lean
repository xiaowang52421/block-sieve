import BSV2.SweepArgs

/-! Export the isolated coefficient before reusing the workspace.
A step may not disturb the other isolated coefficients. -/
namespace BSV2.RAM.Packets.Sweep
open BSV2.Bundle Expr Finset
open Prefix (capacity Account total)
variable {P : Sweep} {n b B v W i : ℕ} {m u : Mem} {mode : Bool}
  {F : ℕ → ℕ → ZMod b} {G : ℕ → ZMod b}

def one (mode : Bool) (b : ℕ) : Cmd :=
  .seq (.call (args mode) (process mode b)) (.store (op .add (reg 13) (reg 0)) (load (reg 14)))

def stepCmd (mode : Bool) (b : ℕ) : Cmd :=
  .save (op .add (reg 5) (op .add (reg 0) (lit 1))) (one mode b)

structure Sent (P : Sweep) (n v : ℕ) (F : ℕ → ℕ → ZMod b) (G : ℕ → ZMod b) (m u : Mem) : Prop where
  writes : Keeps P.a (P.space n) m u
  table : Account b n P.a u
  outer : u (P.o+v) = (dirMul (F v) G v).val
  other : ∀ j ∈ P.interval, j≠v → u (P.o+j) = m (P.o+j)
  sum : ∀ j ≤ n.sqrt, total b n P.a u j = total b n P.a m j + contribution v (F v) G j

theorem Valid.one_ok [NeZero b] (z : P.Valid mode n b W B)
    (S : P.Source mode n F G m) (ha : Account b n P.a m)
    (hv : v∈P.interval) (s : Mem) (i : ℕ) :
    ∃ u, Cmd.Runs m (P.inside s n i v) B (39+pointTime n W v) u (one mode b) ∧
      P.Sent n v F G m u := by
  let f := P.inside s n i v
  obtain ⟨u,U,hu⟩ := z.invoke S ha hv s i
  have ht := (mem_Ioc.mp hv).2
  have hb := z.bounds
  have ho := z.output
  have O := slot_ok u 13 (s:=f) (x:=P.o) rfl (by omega : P.o≤B)
  have V := slot_ok u 0 (s:=f) (x:=v) rfl (by omega : v≤B)
  have Y := slot_ok u 14 (s:=f) (x:=P.w) rfl (by omega : P.w≤B)
  let q := dirMul (F v) G v
  have A := Cmd.store_ok (add_ok O V (by omega))
    (read_ok Y hu.outer (val_fits (z.site hv).modFits q))
  have K : Keeps P.a (P.space n) m u := hu.writes.hull le_rfl
    (by unfold space; omega) (by omega) (by unfold space; omega)
  have E : Keeps P.o (P.hi+1) u (write u (P.o+v) q.val) :=
    Keeps.write_at (by omega) (by omega) _
  have H := Prefix.account_fixed hu.pending E ho
  refine ⟨_,(Cmd.seq_ok U A).mono (by omega),
    K.trans (E.subset (by omega) (by unfold space; omega)),H.1,ite_eq_left rfl,?_,?_⟩
  · intro j hj hj'
    have h := (mem_Ioc.mp hj).2
    rw [write,ite_eq_right (by omega : P.o+j≠P.o+v)]
    exact hu.writes _ (Or.inr (by omega)) (Or.inl (by omega))
  · intro j hj
    rw [H.2,hu.sum j hj]

theorem Valid.step_ok [NeZero b] (z : P.Valid mode n b W B)
    (S : P.Source mode n F G m) (ha : Account b n P.a m) (hi : i<P.length) (s : Mem) :
    ∃ u, Cmd.Runs m (push (P.regs s n) i) B (45+pointTime n W (P.item i)) u
      (stepCmd mode b) ∧ P.Sent n (P.item i) F G m u := by
  let f := push (P.regs s n) i
  have hb := z.bounds
  have hu := z.order
  have hv := mem hi
  have hl := (mem_Ioc.mp hv).2
  unfold item at hl
  have I := slot_ok m 0 (s:=f) (x:=i) rfl (by omega : i≤B)
  have L := slot_ok m 5 (s:=f) (x:=P.lo) rfl (by omega : P.lo≤B)
  have V := add_ok L (add_ok I (lit_ok _ _ (by omega : 1≤B)) (by omega)) (by omega)
  obtain ⟨u,U,hu'⟩ := z.one_ok S ha hv s i
  exact ⟨u,(Cmd.save_ok V U).mono (by omega),hu'⟩

end BSV2.RAM.Packets.Sweep
