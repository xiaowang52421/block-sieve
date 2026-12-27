import BSV2.RecoverInputs

/-! A prefix scan of the scalar column produced by the low sweep.
Only the immediately preceding output is read. -/
namespace BSV2.RAM.Recovery
open Expr Finset
open Prefix (Input)
variable {n b B x y i : ℕ} {m u : Mem} {F G : ℕ → ZMod b}

def prefixRegs (s : Mem) (n x y : ℕ) := frame s [n.sqrt,x,y]
def running (b : ℕ) := fill 1 0
  (plus b (branch (reg 1) (load (op .add (reg 4) (reg 1))) (lit 0))
    (load (op .add (reg 5) (reg 0))))

theorem running_ok [NeZero b] (hb : ModFits b B) (s : Mem)
    (he : x+n.sqrt≤y) (hy : y+n.sqrt+1≤B) (hf : Input m n y F) :
    ∃ u, Cmd.Runs m (prefixRegs s n x y) B (fillTime n 13) u (running b) ∧
      Keeps (x+1) n.sqrt m u ∧ Input u n x (pref F) := by
  let f := prefixRegs s n x y
  refine fill_ok (s:=f) (x:=x) (n:=n) (i:=1) (j:=0) rfl rfl (by omega) (pref F) ?_
  intro i hi u hu hprev
  let g := atIndex f x i
  have I := slot_ok u 1 (s:=g) (x:=i) rfl (by omega : i≤B)
  have J := slot_ok u 0 (s:=g) (x:=i+1) rfl (by omega : i+1≤B)
  have X := slot_ok u 4 (s:=g) (x:=x) rfl (by omega : x≤B)
  have Y := slot_ok u 5 (s:=g) (x:=y) rfl (by omega : y≤B)
  have H : Runs u g B 6 (pref F i).val (branch (reg 1)
      (load (op .add (reg 4) (reg 1))) (lit 0)) := by
    by_cases h : i=0
    · rw [h] at I ⊢
      rw [pref_zero,ZMod.val_zero]
      exact (no_ok I _ (lit_ok _ _ (Nat.zero_le _))).mono (by omega)
    · have hh : u (x+i) = (pref F i).val := by
        have h' := hprev (i-1) (by omega)
        dsimp only at h'
        rwa [show x+1+(i-1)=x+i by omega,Nat.sub_add_cancel (by omega)] at h'
      exact yes_ok I h (read_ok (add_ok X I (by omega)) hh (val_fits hb _)) _
  have hx := hf.right hu (by omega) _ (mem_initial.mpr ⟨Nat.succ_pos i,hi⟩)
  have A := read_ok (add_ok Y J (by omega)) hx (val_fits hb _)
  rw [show pref F (i+1)=pref F i+F (i+1) by
    unfold pref initial; rw [sum_Icc_succ_top (by omega)]]
  exact plus_ok hb H A

theorem low_column {P : Packets.Sweep} (he : P.interval=initial n.sqrt)
    (hc : P.Columns u (Packets.Sweep.column (fun _ => Packets.restrictSmall n F)
      (Packets.restrictSmall n G))) : Input u n P.o (dirMul F G) := by
  intro v hv
  have h := hc v (he.symm ▸ hv)
  rwa [Packets.Sweep.column,Packets.restrict_dir F G hv] at h

end BSV2.RAM.Recovery
