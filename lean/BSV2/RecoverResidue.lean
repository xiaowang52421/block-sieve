import BSV2.RecoverMask

/-! Implement the signed residue test by a nonnegative difference
before reducing. Zero is excluded by the branch convention. -/
namespace BSV2.RAM.Recovery
open Expr Packets
variable {n S i j k b B g x a : ℕ} {m s : Mem} {L : Labels n S}

def difference (i j c d : ℕ) := (i+j+c%64+64-d%64)%64
def signal (i j c d : ℕ) :=
  if 6 < difference i j c d then 0 else difference i j c d

theorem signal_iff (i j c d : ℕ) :
    signal i j c d ≠ 0 ↔ residue i j (c%64) (d%64) := by
  unfold signal difference residue
  split <;> omega

def addRegs (s : Mem) (n x a g t i j : ℕ) :=
  frame s [n.sqrt,x,a,g,t,i,j,n,Bundle.bits n]
def diffE :=
  op .mod (op .sub (op .add (op .add (op .add (reg 8) (reg 9))
    (tagMod 6 1)) (lit 64)) (op .mod (reg 7) (lit 64))) (lit 64)
def signalE := save diffE (branch (op .lt (lit 6) (reg 0)) (lit 0) (reg 0))

theorem signal_ok (z : Scale n b B) (ht : Tags m n g L.C)
    (hg : g+n.sqrt≤B) (hi : i<64) (hj : j<64) (hk : k<n.sqrt) (s : Mem) (x a : ℕ) :
    Runs m (atIndex (addRegs s n x a g (cutoff n S) i j) x k) B 25
      (signal i j (L.C (k+1)) (cutoff n S)) signalE := by
  let f := atIndex (addRegs s n x a g (cutoff n S) i j) x k
  have hh := z.limits
  have hp := mem_initial.mpr ⟨Nat.succ_pos k,hk⟩
  have C := tag_ok (s:=f) (i:=6) (j:=1) (k:=k) z ht hg rfl rfl hk
    ((C_lt_cap L hp).le.trans (label_bounds z L).1)
  have I := slot_ok m 8 (s:=f) (x:=i) rfl (by omega : i≤B)
  have J := slot_ok m 9 (s:=f) (x:=j) rfl (by omega : j≤B)
  have D := slot_ok m 7 (s:=f) (x:=cutoff n S) rfl (label_bounds z L).2
  have K := lit_ok m f (by omega : 64≤B)
  have X := add_ok (add_ok (add_ok I J (by omega)) C (by omega)) K (by omega)
  let d := difference i j (L.C (k+1)) (cutoff n S)
  have M : Runs m f B 19 d diffE := mod_ok (sub_ok X (mod_ok D K (by decide))) K (by decide)
  have R := slot_ok m 0 (s:=push f d) (x:=d) rfl (result_le M)
  have T := lt_ok (lit_ok _ _ (by omega : 6≤B)) R (by omega)
  change Runs m f B 25 (if 6<d then 0 else d) signalE
  split
  · next h =>
    rw [ite_eq_left h] at T
    exact save_ok M (yes_ok T one_ne_zero (lit_ok _ _ (Nat.zero_le _)) _)
  · next h =>
    rw [ite_eq_right h] at T
    exact save_ok M (no_ok T _ R)

end BSV2.RAM.Recovery
