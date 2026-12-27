import BSV2.RAMLower

/-! Execution of an indexed linear DAG at a fixed modulus, including
initialization of the zero wire. Each output can be read using its local
offset. The instruction table itself is an explicit input of this pass. -/
namespace BSV2.RAM.Tape
open Expr Planes Appendix.Gen
variable {I O : Type} {b p N t d L B : ℕ} {m : Mem}

def seed : Cmd :=
  .store (op .add (reg 2) (op .sub (reg 1) (lit 1))) (broadcast 4 (lit 0))

def runDAG (b : ℕ) : Cmd := .seq seed (run b)

variable [NeZero b]

theorem seed_ok (h : Room b L B t d (p+1) N) (s m : Mem) :
    Cmd.Runs m (regs s L t d (p+1) N) B 17 (write m (d+p) (uniform L (0 : ZMod b))) seed := by
  let v := regs s L t d (p+1) N
  have hm := h.data
  have ha := slot_ok m 2 (s:=v) (x:=d) rfl (show d ≤ B by omega)
  have hp := slot_ok m 1 (s:=v) (x:=p+1) rfl (show p+1 ≤ B by omega)
  have hd := sub_ok hp (lit_ok _ _ (show 1 ≤ B by omega))
  rw [Nat.add_sub_cancel] at hd
  have a := add_ok ha hd (by omega)
  have hz := broadcast_ok h.space (s:=v) (k:=4) rfl (d:=(0:ZMod b))
    (lit_ok m v (show (0:ZMod b).val ≤ B by simp))
  rw [ZMod.val_zero] at hz
  exact Cmd.store_ok a hz

variable {e : I ≃ Fin p} {P : DAG (ZMod b) I O} {f : (I → ZMod b) → O → ZMod b}
  {x : I → V b L}

def Answers (e : I ≃ Fin p) (d : ℕ) (P : DAG (ZMod b) I O)
    (f : (I → ZMod b) → O → ZMod b) (x : I → V b L) (w : Mem) :=
  ∀ o, Rep (fun l => f (fun i => x i l) o) (w (d+offset e (P.output o)))

theorem run_dag_ok (s : Mem) (h : Room b L B t d (p+1) P.count)
    (hc : t+4*P.count ≤ d) (hg : Recorded m t (lower e P)) (hx : Loaded e m d x)
    (hf : P.Good f) :
    ∃ w, Cmd.Runs m (regs s L t d (p+1) P.count) B (20+P.count*perGate b) w (runDAG b) ∧
      Keeps (d+p) (P.count+1) m w ∧ Answers e d P f x w := by
  let v := write m (d+p) (uniform L (0:ZMod b))
  have hf' : Keeps (d+p) 1 m v := (Keeps.refl (d+p) 0 m).write_next _
  have hm : Recorded v t (lower e P) := hg.stable (by omega) hf'
  have hload : Loaded e v d x := by
    intro a
    rw [hf' _ (Or.inl (by have := (e a).isLt; omega))]
    exact hx a
  have hz : Rep (0 : V b L) (v (d+p)) := by
    rw [show v (d+p) = uniform L (0:ZMod b) by simp [v,write]]
    exact uniform_rep _ _
  obtain ⟨state,hvalid,hout⟩ := lower_valid e hf x
  obtain ⟨w,hw,hk,hpref⟩ := replay h s hm (seed_prefix e hload hz state) hvalid
  refine ⟨w,(Cmd.seq_ok (seed_ok h s m) hw).mono (by omega),?_,?_⟩
  · intro a ha
    rw [hk _ (by omega),hf' _ (by omega)]
  · intro o
    have he := hpref _ (offset_lt e (hf.1.2 o))
    rw [show memory e x state (offset e (P.output o)) = _ from funext (hout o)] at he
    exact he

end BSV2.RAM.Tape
