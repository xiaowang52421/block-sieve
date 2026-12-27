import BSV2.DirectTerm

/-! The same summation is used once to obtain the outer coefficient
and once per requested complementary divisor. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle Expr
open Boundary (tau)
variable {n b v D B a r w x y q W k t : ℕ} {m s : Mem} {F G : ℕ → ZMod b}
  {mode : Bool} {e : Expr}

def atQuotient (mode : Bool) (b k : ℕ) (e : Expr) :=
  Expr.call [e,reg (1+k),reg (2+k),reg (0+k),reg (11+k),reg (4+k),reg (5+k)]
    (coefficientE mode b)

theorem Site.at_ok [NeZero b] (z : Site n b D a r w B)
    (d : Data mode n v D x y a r F G m) (hv : v ∈ Boundary.V n n.sqrt W)
    (hq : q ∣ v) (he : Runs m s B t q e)
    (S : Mem) (hs : ∀ i, s (i+k) = sample S n b v D x y a r w i) :
    Runs m s B (t+13+coeffTime n v) (dirMul F G q).val (atQuotient mode b k e) := by
  have hp := z.asPage d hv
  have hb := z.bounds
  have hh := d.before
  have ht : tau v ≤ n := (Nat.card_divisors_le_self v).trans hp.le
  have hx := supplied_le (B:=B) d.first z.large (by omega) (by omega)
  have hm := Nat.sqrt_le_self n
  have T := slot_ok m (1+k) (s:=s) (x:=tau v) (hs 1) (by omega : tau v≤B)
  have A := slot_ok m (2+k) (s:=s) (x:=D) (hs 2) (by omega : D≤B)
  have X := slot_ok m (0+k) (s:=s) (x:=x) (hs 0) (by omega : x≤B)
  have Y := slot_ok m (11+k) (s:=s) (x:=y) (hs 11) (by omega : y≤B)
  have N := slot_ok m (4+k) (s:=s) (x:=n) (hs 4) (by omega : n≤B)
  have M := slot_ok m (5+k) (s:=s) (x:=n.sqrt) (hs 5) (by omega : n.sqrt≤B)
  exact (Expr.call_ok (.cons he (.cons T (.cons A (.cons X (.cons Y (.cons N (.cons M .nil)))))))
    (z.coefficient_ok d hv hq s)).mono (by omega)

def outerE (mode : Bool) (b : ℕ) := atQuotient mode b 0 (reg 3)
def localE (mode : Bool) (b : ℕ) := atQuotient mode b 2 (op .div (reg 5) (reg 0))

theorem Site.outer_ok [NeZero b] (z : Site n b D a r w B)
    (d : Data mode n v D x y a r F G m) (hv : v ∈ Boundary.V n n.sqrt W) (s : Mem) :
    Runs m (sample s n b v D x y a r w) B (14+coeffTime n v) (dirMul F G v).val
      (outerE mode b) := by
  have hp := z.asPage d hv
  have V := slot_ok m 3 (s:=sample s n b v D x y a r w) (x:=v) rfl
    (hp.le.trans ((Nat.le_add_right ..).trans hp.small))
  exact z.at_ok (k:=0) d hv (dvd_refl _) V
    s (fun _ => rfl)

theorem Site.local_ok [NeZero b] (z : Site n b D a r w B)
    (d : Data mode n v D x y a r F G m) (hv : v ∈ Boundary.V n n.sqrt W)
    (ht : t ∈ v.divisors) (s : Mem) (j : ℕ) :
    Runs m (push (push (sample s n b v D x y a r w) j) t) B (16+coeffTime n v)
      (dirMul F G (v/t)).val (localE mode b) := by
  let f := push (push (sample s n b v D x y a r w) j) t
  have hp := z.asPage d hv
  have hh := hp.le.trans ((Nat.le_add_right ..).trans hp.small)
  have V := slot_ok m 5 (s:=f) (x:=v) rfl hh
  have T := slot_ok m 0 (s:=f) (x:=t) rfl ((Nat.le_of_dvd hp.pos (Nat.dvd_of_mem_divisors ht)).trans hh)
  have Q := div_ok V T (Nat.pos_of_mem_divisors ht)
  exact z.at_ok (k:=2) d hv (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ht)) Q
    s (fun _ => rfl)

end BSV2.RAM.Packets
