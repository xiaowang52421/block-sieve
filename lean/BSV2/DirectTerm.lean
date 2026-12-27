import BSV2.DirectRead

/-! Evaluation of one summand using the exceptional divisor decoder.
Only a true divisibility test leads to the second table lookup. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle Expr
open Boundary (tau)
variable {n b v D B a r w x y i j q W : ℕ} {m s : Mem} {F G : ℕ → ZMod b}
  {mode : Bool}

def directRegs (s : Mem) (n v D x y q : ℕ) := frame s [q,tau v,D,x,y,n,n.sqrt]

def timesE (mode : Bool) (b : ℕ) :=
  times b (operandRead mode (reg 6) (reg 8) (reg 9) (reg 0))
    (scalarRead (reg 7) (reg 8) (reg 9) (op .div (reg 3) (reg 0)))

def termE (mode : Bool) (b : ℕ) :=
  save (query false (reg 1) (reg 4))
    (branch (op .mod (reg 3) (reg 0)) (lit 0) (timesE mode b))

theorem Site.term_ok [NeZero b] (z : Site n b D a r w B)
    (d : Data mode n v D x y a r F G m) (hv : v ∈ Boundary.V n n.sqrt W)
    (hq : q ∣ v) (hi : i<tau v) (s : Mem) (j : ℕ) :
    Runs m (push (push (directRegs s n v D x y q) i) j) B (40+directTime n)
      (term F G q (divisor v i)).val (termE mode b) := by
  let f := push (push (directRegs s n v D x y q) i) j
  let g := push f (divisor v i)
  have hp := z.asPage d hv
  have hb := z.bounds
  have hh := d.before
  have hu := (Nat.card_divisors_le_self v).trans hp.le
  have hs := Nat.sqrt_le_self n
  have hd := Nat.pos_of_mem_divisors (divisor_mem hp.pos hi)
  have hq' := (Nat.le_of_dvd hp.pos hq).trans hp.le
  change tau v ≤ n at hu
  have I := slot_ok m 1 (s:=f) (x:=i) rfl (by omega : i≤B)
  have A := slot_ok m 4 (s:=f) (x:=D) rfl (by omega : D≤B)
  have U : Runs m f B (4+directTime n) (divisor v i) (query false (reg 1) (reg 4)) :=
    query_ok hp (full_budget hv) false I A
  have P := slot_ok m 0 (s:=g) (x:=divisor v i) rfl (result_le U)
  have Q := slot_ok m 3 (s:=g) (x:=q) rfl (by omega : q≤B)
  have T := mod_ok Q P hd
  unfold term termE
  by_cases he : divisor v i ∣ q
  · rw [ite_eq_left he]
    rw [Nat.mod_eq_zero_of_dvd he] at T
    have hx := supplied_le (B:=B) d.first z.large (by omega) (by omega)
    have X := slot_ok m 6 (s:=g) (x:=x) rfl hx
    have Y := slot_ok m 7 (s:=g) (x:=y) rfl (by omega : y≤B)
    have N := slot_ok m 8 (s:=g) (x:=n) rfl (by omega : n≤B)
    have M := slot_ok m 9 (s:=g) (x:=n.sqrt) rfl (by omega : n.sqrt≤B)
    have ho := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hq hp.pos) he) hd
    have L := operandRead_ok z.large d.first (by omega) hd X N M P
    have R := scalarRead_ok z.large d.second d.small (by omega) ho Y N M (div_ok Q P hd)
    exact (save_ok U (no_ok T _ (times_ok z.modFits L R))).mono (by omega)
  · rw [ite_eq_right he,ZMod.val_zero]
    have hn : q % divisor v i ≠ 0 := fun h => he (Nat.dvd_of_mod_eq_zero h)
    exact (save_ok U (yes_ok T hn (lit_ok _ _ (Nat.zero_le _)) _)).mono (by omega)

def coefficientE (mode : Bool) (b : ℕ) := sumMod b (reg 1) (termE mode b)
def coeffTime (n v : ℕ) := 4+tau v*(47+directTime n)

theorem Site.coefficient_ok [NeZero b] (z : Site n b D a r w B)
    (d : Data mode n v D x y a r F G m) (hv : v ∈ Boundary.V n n.sqrt W)
    (hq : q ∣ v) (s : Mem) :
    Runs m (directRegs s n v D x y q) B (coeffTime n v) (dirMul F G q).val
      (coefficientE mode b) := by
  have hp := z.asPage d hv
  have hn := hp.small
  have ht : tau v ≤ n := (Nat.card_divisors_le_self v).trans hp.le
  have T := slot_ok m 1 (s:=directRegs s n v D x y q) (x:=tau v) rfl (by omega : tau v≤B)
  rw [← term_sum hp.pos hq]
  exact (sum_ok z.modFits T _ (fun _ hi z' => z.term_ok d hv hq hi s z'.val)).mono
    (by unfold coeffTime; exact le_of_eq (by ring))

end BSV2.RAM.Packets
