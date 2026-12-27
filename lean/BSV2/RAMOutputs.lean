import BSV2.RAMNet
import BSV2.RAMStream

/-! Replaying an indexed DAG and gathering its (possibly repeated)
output references into a contiguous vector. All library calls pass
their parameters through finitely many explicit register moves. -/
namespace BSV2.RAM.Tape
open Expr Appendix.Gen Planes
variable {I O : Type} {b p q t a d L B N : ℕ} {m : Mem}

def endAt (d p N : ℕ) := d+(p+1)+N
def callRegs (s : Mem) (L t a d p q N : ℕ) := regs (push (push s a) q) L t d (p+1) N

def outputs : Cmd :=
  .save (reg 6) (.save (reg 3) (.save (reg 7)
    (.save (op .add (op .add (reg 5) (reg 4)) (reg 3)) gather)))

def execute (b : ℕ) : Cmd := .seq (runDAG b) outputs
def duration (b N q : ℕ) := 35+N*perGate b+q*14

def Refs (e : I ≃ Fin p) (u : O ≃ Fin q) (P : DAG (ZMod b) I O) (m : Mem) (a : ℕ) :=
  ∀ o, m (a+(u o).val) = offset e (P.output o)

theorem outputs_ok (s : Mem) (hb : endAt d p N+q ≤ B) (ha : a+q ≤ d)
    (hs : ∀ r < q, d+m (a+r) < endAt d p N)
    (hv : ∀ r < q, m (d+m (a+r)) ≤ B) :
    ∃ w, Cmd.Runs m (callRegs s L t a d p q N) B (15+q*14) w outputs ∧
      Keeps (endAt d p N) q m w ∧ ∀ r < q, w (endAt d p N+r) = m (d+m (a+r)) := by
  let z := callRegs s L t a d p q N
  let v := push (push (push z a) d) q
  have h := hb
  unfold endAt at h
  have x := slot_ok m 6 (s:=z) (x:=a) rfl (show a ≤ B by omega)
  have y := slot_ok m 3 (s:=push z a) (x:=d) rfl (show d ≤ B by omega)
  have c := slot_ok m 7 (s:=push (push z a) d) (x:=q) rfl (show q ≤ B by omega)
  have d' := slot_ok m 5 (s:=v) (x:=d) rfl (show d ≤ B by omega)
  have e := slot_ok m 4 (s:=v) (x:=p+1) rfl (show p+1 ≤ B by omega)
  have f := slot_ok m 3 (s:=v) (x:=N) rfl (show N ≤ B by omega)
  have lo := add_ok (add_ok d' e (by omega)) f (by omega)
  obtain ⟨w,hw,hp⟩ := gather_ok z hb (by unfold endAt; omega) (by unfold endAt; omega) hs hv
  exact ⟨w,(Cmd.save_ok x (Cmd.save_ok y (Cmd.save_ok c (Cmd.save_ok lo hw)))).mono
    (by omega),hp⟩

variable [NeZero b] {e : I ≃ Fin p} {u : O ≃ Fin q} {P : DAG (ZMod b) I O}
  {f : (I → ZMod b) → O → ZMod b} {x : I → V b L}

theorem execute_ok (s : Mem) (h : Room b L B t d (p+1) P.count)
    (hb : endAt d p P.count+q ≤ B) (hc : t+4*P.count ≤ d) (ha : a+q ≤ d)
    (hg : Recorded m t (lower e P)) (hr : Refs e u P m a) (hx : Loaded e m d x)
    (hf : P.Good f) :
    ∃ w, Cmd.Runs m (callRegs s L t a d p q P.count) B (duration b P.count q) w (execute b) ∧
      Keeps (d+p) (1+P.count+q) m w ∧
      Loaded u w (endAt d p P.count) (fun o l => f (fun i => x i l) o) := by
  obtain ⟨v,hv,hk,hy⟩ := run_dag_ok (push (push s a) q) h hc hg hx hf
  have hmap (o : O) : v (a+(u o).val) = offset e (P.output o) := by
    rw [hk _ (Or.inl (by have := (u o).isLt; omega)),hr]
  have hdest (r : ℕ) (h' : r < q) : d+v (a+r) < endAt d p P.count := by
    have hm := hmap (u.symm ⟨r,h'⟩)
    rw [u.apply_symm_apply] at hm
    rw [hm,endAt]
    have := offset_lt e (hf.1.2 (u.symm ⟨r,h'⟩))
    omega
  have hval (r : ℕ) (h' : r < q) : v (d+v (a+r)) ≤ B := by
    have hm := hmap (u.symm ⟨r,h'⟩)
    rw [u.apply_symm_apply] at hm
    rw [hm]
    exact (hy _).1.le.trans h.space.fits
  obtain ⟨w,hw,hkw,he⟩ := outputs_ok (t:=t) (L:=L) s hb ha hdest hval
  refine ⟨w,(Cmd.seq_ok hv hw).mono (by unfold duration; omega),?_,?_⟩
  · intro i hi
    rw [hkw _ (by unfold endAt; omega),hk _ (by omega)]
  · intro o
    rw [he _ (u o).isLt,hmap]
    exact hy o

end BSV2.RAM.Tape
