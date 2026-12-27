import BSV2.RecoverResidue

/-! The label-dependent repair and both unconditional outer additions
share an in-place accumulator. -/
namespace BSV2.RAM.Recovery
open Expr Packets
open Prefix (capacity location Legal Input Output)
variable {n S i j k b B g x a : ℕ} {m : Mem} {L : Labels n S}
  {F Q : ℕ → ZMod b}

def pendingE := op .mod (load (firstCell (reg 5) (reg 10) (reg 0))) (op .shl (lit 1) (reg 11))
def addProgram (weighted : Bool) (b : ℕ) :=
  fill 1 0 (plus b (readVector 4 0) (if weighted then branch signalE pendingE (lit 0) else pendingE))
def select (weighted : Bool) (L : Labels n S) (i j : ℕ) (Q : ℕ → ZMod b) (t : ℕ) :=
  if weighted then classWeight L t i j * Q t else Q t

structure Result (m : Mem) (n a : ℕ) (Q : ℕ → ZMod b) : Prop where
  clean : Prefix.Account b n a m
  output : Output m n a Q

theorem Result.right {u : Mem} (h : Result m n a Q)
    (hk : Keeps x k m u) (ha : x+k≤a) : Result u n a Q := by
  constructor
  · intro v i hi
    rw [hk _ (Or.inr (ha.trans (hi.location a).1))]
    exact h.clean _ _ hi
  · intro t ht
    have hh : Legal n t 0 := ⟨ht,Nat.zero_le _⟩
    rw [hk _ (Or.inr (ha.trans (hh.location a).1))]
    exact h.output t ht

theorem pending_ok (z : Scale n b B) (hQ : Result m n a Q)
    (ha : a+capacity n≤B) (hk : k<n.sqrt) (s : Mem) (x g t i j : ℕ) :
    Runs m (atIndex (addRegs s n x a g t i j) x k) B 12 (Q (k+1)).val pendingE := by
  let f := atIndex (addRegs s n x a g t i j) x k
  have hl := z.limits
  have hm := Nat.sqrt_le_self n
  have hb : Bundle.bits n<Bundle.base n := Nat.lt_two_pow_self
  have he := z.large.base_le.trans z.large.table_size
  have hp : Legal n (k+1) 0 := ⟨mem_initial.mpr ⟨Nat.succ_pos _,hk⟩,Nat.zero_le _⟩
  have A := slot_ok m 5 (s:=f) (x:=a) rfl (by omega : a≤B)
  have N := slot_ok m 10 (s:=f) (x:=n) rfl (by omega : n≤B)
  have K := slot_ok m 0 (s:=f) (x:=k+1) rfl (by omega : k+1≤B)
  have D := slot_ok m 11 (s:=f) (x:=Bundle.bits n) rfl (by omega : Bundle.bits n≤B)
  have R : Runs m f B 3 (Bundle.base n) (op .shl (lit 1) (reg 11)) :=
    exp_ok D (by change Bundle.base n ≤ B; omega)
  have X := firstCell_ok ha hp A N K
  have hu := (hQ.clean _ _ hp).1.trans_le z.large.table_size
  rw [← hQ.output _ hp.1]
  exact mod_ok (load_ok X (hu.le.trans (by omega))) R (Bundle.base_pos n)

theorem selected_ok (z : Scale n b B) (ht : Tags m n g L.C)
    (hQ : Result m n a Q) (hg : g+n.sqrt≤B) (ha : a+capacity n≤B)
    (hi : i<64) (hj : j<64) (hk : k<n.sqrt) (s : Mem) (x : ℕ) (weighted : Bool) :
    Runs m (atIndex (addRegs s n x a g (cutoff n S) i j) x k) B 38
      (select weighted L i j Q (k+1)).val
      (if weighted then branch signalE pendingE (lit 0) else pendingE) := by
  have R := pending_ok z hQ ha hk s x g (cutoff n S) i j
  cases weighted with
  | false => exact R.mono (by omega)
  | true =>
    have H := signal_ok z ht hg hi hj hk s x a
    simp only [select,↓reduceIte,classWeight]
    by_cases hr : residue i j (L.C (k+1)%64) (cutoff n S%64)
    · rw [ite_eq_left hr,one_mul]
      exact yes_ok H ((signal_iff ..).mpr hr) R _
    · rw [ite_eq_right hr,zero_mul,ZMod.val_zero]
      rw [not_ne_iff.mp (mt (signal_iff ..).mp hr)] at H
      exact (no_ok H _ (lit_ok _ _ (Nat.zero_le _))).mono (by omega)

theorem addProgram_ok [NeZero b] (z : Scale n b B) (ht : Tags m n g L.C)
    (hf : Input m n x F) (hQ : Result m n a Q) (hg : g+n.sqrt≤x)
    (hx : x+n.sqrt<a) (ha : a+capacity n≤B)
    (hi : i<64) (hj : j<64) (s : Mem) (weighted : Bool) :
    ∃ u, Cmd.Runs m (addRegs s n x a g (cutoff n S) i j) B (fillTime n 45) u
      (addProgram weighted b) ∧ Keeps (x+1) n.sqrt m u ∧
      Input u n x (fun t => F t + select weighted L i j Q t) := by
  let f := addRegs s n x a g (cutoff n S) i j
  refine fill_ok (s:=f) (x:=x) (n:=n) (i:=1) (j:=0) rfl rfl (by omega)
    (fun t => F t+select weighted L i j Q t) ?_
  intro k hk u hu _
  let v := atIndex f x k
  have h := mem_initial.mpr ⟨Nat.succ_pos k,hk⟩
  have A := pair_ok u (s:=v) (i:=4) (j:=0) (a:=x) (b:=k+1) rfl rfl (by omega : x+(k+1)≤B)
  have H := read_ok A ((keep_current hu).trans (hf _ h)) (val_fits z.tables.modulus _)
  have R := selected_ok z (L:=L) (ArrayAt.left ht hu (by omega))
    (hQ.right hu (by omega)) (by omega) ha hi hj hk s x weighted
  exact plus_ok z.tables.modulus H R

end BSV2.RAM.Recovery
